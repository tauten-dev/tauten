import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.alloy4.Err;
import edu.mit.csail.sdg.alloy4.ErrorSyntax;
import edu.mit.csail.sdg.alloy4.ErrorType;
import edu.mit.csail.sdg.alloy4.ErrorWarning;
import edu.mit.csail.sdg.alloy4.Pair;
import edu.mit.csail.sdg.alloy4.Pos;
import edu.mit.csail.sdg.alloy4.Util;
import edu.mit.csail.sdg.ast.Assert;
import edu.mit.csail.sdg.ast.Command;
import edu.mit.csail.sdg.ast.CommandScope;
import edu.mit.csail.sdg.ast.Decl;
import edu.mit.csail.sdg.ast.Expr;
import edu.mit.csail.sdg.ast.ExprBadCall;
import edu.mit.csail.sdg.ast.ExprBadJoin;
import edu.mit.csail.sdg.ast.ExprBinary;
import edu.mit.csail.sdg.ast.ExprCall;
import edu.mit.csail.sdg.ast.ExprChoice;
import edu.mit.csail.sdg.ast.ExprConstant;
import edu.mit.csail.sdg.ast.ExprHasName;
import edu.mit.csail.sdg.ast.ExprITE;
import edu.mit.csail.sdg.ast.ExprLet;
import edu.mit.csail.sdg.ast.ExprList;
import edu.mit.csail.sdg.ast.ExprQt;
import edu.mit.csail.sdg.ast.ExprUnary;
import edu.mit.csail.sdg.ast.ExprVar;
import edu.mit.csail.sdg.ast.Func;
import edu.mit.csail.sdg.ast.Sig;
import edu.mit.csail.sdg.parser.CompLexer;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompSym;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.parser.Macro;
import java.io.BufferedReader;
import java.io.File;
import java.io.InputStream;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.io.StringReader;
import java.lang.reflect.Field;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.MessageDigest;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.jar.JarFile;
import java.util.jar.Manifest;
import java_cup.runtime.Symbol;

/**
 * Reads an Alloy model with Alloy's own lexer, parser and type checker and writes what they
 * produced as one line of JSON, the tree file (schema tauten.alloy-tree/1; see README.md).
 *
 * AlsTree MODEL.als   writes the tree file of one model
 * AlsTree --serve     reads one path per line on standard input, writes one tree file per line
 *
 * A model that Alloy refuses gives a document with an "error"; the exit code is 0 then too. The
 * program decides nothing about clauses, polarity or time: it serialises Alloy's structures,
 * converts positions to offsets and joins the two trees Alloy can give, because neither is enough:
 * the tree the grammar built (structure and positions, names unresolved) and the tree after type
 * checking (what each name means, but macros expanded and brackets forgotten).
 */
public final class AlsTree {

    static final String SCHEMA = "tauten.alloy-tree/1";

    public static void main(String[] args) throws Exception {
        PrintStream out = new PrintStream(System.out, false, "UTF-8");
        if (args.length == 1 && args[0].equals("--serve")) {
            BufferedReader in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
            for (String path; (path = in.readLine()) != null;) {
                out.print(read(path) + "\n");
                out.flush();
            }
        } else if (args.length == 1 && !args[0].startsWith("-")) {
            out.print(read(args[0]) + "\n");
            out.flush();
        } else {
            System.err.println("usage: AlsTree MODEL.als | AlsTree --serve");
            System.exit(2);
        }
    }

    static String read(String path) throws Exception {
        try {
            return json(new AlsTree(path).document());
        } catch (Err e) {
            String kind = e instanceof ErrorSyntax ? "syntax" : e instanceof ErrorType ? "type" : "fatal";
            return json(obj("schema", SCHEMA, "error", obj("kind", kind, "file", new File(e.pos.filename).getName(),
                            "line", e.pos.y, "column", e.pos.x, "message", e.msg)));
        }
    }

    // ---------------------------------------------------------------- one source file

    /** The text of a file as Alloy read it, its tokens, and offsets in Unicode code points. */
    static final class Source {

        final String     path, role, text;
        final CompModule raw;                  // as the grammar built it, names unresolved
        final int[]      points, starts;       // code points before each UTF-16 unit; unit offset of each line
        int[][]          tokens;               // [start, end)
        String[]         words;                // the text of each token
        final Map<Long,Set<Object>> meaning = new HashMap<>();  // token range -> what Alloy resolved there

        Source(String path, String role, String text) {
            this.path = path;
            this.role = role;
            this.text = text;
            points = new int[text.length() + 1];
            List<Integer> lines = new ArrayList<>(List.of(0));
            for (int i = 0; i < text.length(); i++) {
                points[i + 1] = points[i] + (Character.isLowSurrogate(text.charAt(i)) ? 0 : 1);
                if (isNewline(text.charAt(i)))
                    lines.add(i + 1);
            }
            starts = lines.stream().mapToInt(i -> i).toArray();
            raw = role.equals("library") ? null : CompUtil.parseOneModule(text);
        }

        /** The characters at which Alloy's generated lexer starts a new line (`\r` was replaced before). */
        static boolean isNewline(char c) {
            return c == '\n' || c == '\u0085' || c == '\u2028' || c == '\u2029';
        }

        void lex() throws Exception {
            CompLexer lexer = new CompLexer(new StringReader(text));
            lexer.alloy_seenDollar = new ArrayList<>();
            List<int[]> found = new ArrayList<>();
            List<String> text = new ArrayList<>();
            for (Symbol s; (s = lexer.next_token()).sym != CompSym.EOF;) {
                int a = starts[s.pos.y - 1] + s.pos.x - 1, b = starts[s.pos.y2 - 1] + s.pos.x2;
                String word = this.text.substring(a, b);
                int[] last = found.isEmpty() ? new int[] {0, 0} : found.get(found.size() - 1);
                if (word.isBlank() || Character.isWhitespace(word.charAt(0)) || points[a] < last[1])
                    throw new IllegalStateException(path + ": the lexer's position " + s.pos + " is not a token of the text");
                found.add(new int[] {points[a], points[b]});
                text.add(word);
            }
            tokens = found.toArray(new int[0][]);
            words = text.toArray(new String[0]);
        }

        static boolean known(Pos p) {
            return p != null && !p.equals(Pos.UNKNOWN) && p.y2 > 0;
        }

        /** Alloy's position (1-based, end inclusive, UTF-16 columns) as offsets. */
        int[] range(Pos p) {
            return new int[] {points[starts[p.y - 1] + p.x - 1], points[starts[p.y2 - 1] + p.x2]};
        }

        /** Index of the first token that starts at or after an offset. */
        int from(int offset) {
            int lo = 0, hi = tokens.length;
            while (lo < hi) {
                int mid = (lo + hi) / 2;
                if (tokens[mid][0] < offset)
                    lo = mid + 1;
                else
                    hi = mid;
            }
            return lo;
        }

        String word(int token) {
            return token >= 0 && token < words.length ? words[token] : "";
        }

        /** The extent of a node: Alloy forgets brackets, so its span is widened by whole tokens until
            the brackets in it are balanced; the word `let` belongs to its formula, and the empty
            brackets of a call without arguments to the call. */
        int[] extent(Expr e) {
            int[] span = range(e.span());
            int i = from(span[0]), j = from(span[1]) - 1;
            if (e instanceof ExprLet && word(i - 1).equals("let"))
                i--;
            while (true) {
                int open = 0, closed = 0;
                for (int k = i; k <= j; k++) {
                    String w = words[k];
                    if (w.equals("(") || w.equals("[") || w.equals("{"))
                        open++;
                    else if (w.equals(")") || w.equals("]") || w.equals("}")) {
                        if (open > 0)
                            open--;
                        else
                            closed++;
                    }
                }
                if (open == 0 && closed == 0) {
                    while (word(j + 1).equals("[") && word(j + 2).equals("]"))
                        j += 2;
                    return new int[] {tokens[i][0], tokens[j][1]};
                }
                i -= closed;
                j += open;
                if (i < 0 || j >= tokens.length)
                    throw new IllegalStateException(path + ": no balanced extent at " + e.span());
            }
        }

        static long key(int[] range) {
            return (long) range[0] << 32 | range[1];
        }
    }

    // ---------------------------------------------------------------- the document

    private final Path                       dir;
    private final CompModule                 world;
    private final List<Object>               warnings   = new ArrayList<>();
    private final Map<String,Source>         sources    = new LinkedHashMap<>();   // by Alloy's file name
    private final List<Source>               files      = new ArrayList<>();
    private final List<Map<String,Object>>   paragraphs = new ArrayList<>();
    private final Map<String,Integer>        declared   = new HashMap<>();         // "file:offset" of a name -> paragraph
    private final Map<String,Integer>        targetOf   = new HashMap<>();
    private final List<Object>               targets    = new ArrayList<>(), unresolved = new ArrayList<>();

    AlsTree(String path) throws Exception {
        String name = Util.canon(path);
        dir = Path.of(name).getParent();
        List<ErrorWarning> warned = new ArrayList<>();
        Map<String,String> loaded = new LinkedHashMap<>();
        String first = Util.readAll(name);
        if (first.startsWith("---\n") || name.toLowerCase().endsWith(".md"))
            throw new ErrorSyntax(new Pos(name, 1, 1), "A model embedded in Markdown is not supported.");
        world = CompUtil.parseEverything_fromFile(new A4Reporter() {
            @Override
            public void warning(ErrorWarning w) {
                warned.add(w);
            }
        }, loaded, name);
        for (Map.Entry<String,String> e : loaded.entrySet()) {
            String file = e.getKey();
            String role = file.equals(name) ? "root" : file.startsWith(Util.jarPrefix()) ? "library" : "local";
            Source src = new Source(file, role, Util.convertLineBreak(e.getValue()));
            sources.put(file, src);
            files.add(src);
            if (src.raw != null)
                src.lex();
        }
        for (CompModule m : world.getAllReachableModules()) {
            Source src = sources.get(m.pos().filename);
            if (src != null && src.raw != null)
                resolved(m, src);
        }
        for (ErrorWarning w : warned)
            warnings.add(obj("file", new File(w.pos.filename).getName(), "line", w.pos.y, "column", w.pos.x, "message", w.msg));
    }

    Object document() throws Exception {
        for (Source src : files)
            if (src.raw != null)
                outline(src);
        for (Runnable fill : bodies)
            fill.run();
        List<Object> commands = commands();
        List<Object> listed = new ArrayList<>();
        for (Source src : files) {
            String module = src.raw == null || src.raw.getModuleName().equals("unknown") ? null : src.raw.getModuleName();
            listed.add(obj("path", shown(src), "role", src.role, "module", module, "text_sha256",
                            hex(src.text.getBytes(StandardCharsets.UTF_8)), "tokens", src.tokens));
        }
        return obj("schema", SCHEMA, "alloy", alloy(), "files", listed, "paragraphs", paragraphs, "commands", commands,
                   "targets", targets, "unresolved", unresolved, "warnings", warnings);
    }

    /** Relative to the model's directory, or to the library in the JAR. */
    private String shown(Source src) {
        if (src.role.equals("library"))
            return src.path.substring((Util.jarPrefix() + "models/").length()).replace('\\', '/');
        return dir.relativize(Path.of(src.path)).toString().replace('\\', '/');
    }

    private static Object alloy;

    private static Object alloy() throws Exception {
        if (alloy == null) {
            File jar = new File(CompUtil.class.getProtectionDomain().getCodeSource().getLocation().toURI());
            try (JarFile f = new JarFile(jar)) {
                Manifest m = f.getManifest();
                alloy = obj("bundle_version", m.getMainAttributes().getValue("Bundle-Version"), "git_sha",
                            m.getMainAttributes().getValue("Git-SHA"), "jar_sha256", hex(Files.readAllBytes(jar.toPath())));
            }
        }
        return alloy;
    }

    // ---------------------------------------------------------------- the resolved tree: what names mean

    private void resolved(CompModule m, Source src) {
        for (Pair<String,Expr> f : m.getAllFacts())
            meanings(f.b, src);
        for (Assert a : m.getAllAssertions())
            meanings(a.expr, src);
        for (Func f : m.getAllFunc()) {
            meanings(f.getBody(), src);
            meanings(f.returnDecl, src);
            for (Decl d : f.decls)
                meanings(d.expr, src);
        }
        for (Sig s : m.getAllSigs()) {
            for (Expr f : s.getFacts())
                meanings(f, src);
            for (Decl d : s.getFieldDecls())
                meanings(d.expr, src);
        }
    }

    private static List<Expr> children(Expr e) {
        List<Expr> out = new ArrayList<>();
        if (e instanceof ExprUnary)
            out.add(((ExprUnary) e).sub);
        else if (e instanceof ExprBinary)
            out.addAll(List.of(((ExprBinary) e).left, ((ExprBinary) e).right));
        else if (e instanceof ExprBadJoin)
            out.addAll(List.of(((ExprBadJoin) e).left, ((ExprBadJoin) e).right));
        else if (e instanceof ExprITE)
            out.addAll(List.of(((ExprITE) e).cond, ((ExprITE) e).left, ((ExprITE) e).right));
        else if (e instanceof ExprLet)
            out.addAll(List.of(((ExprLet) e).expr, ((ExprLet) e).sub));
        else if (e instanceof ExprList)
            out.addAll(((ExprList) e).args);
        else if (e instanceof ExprCall)
            out.addAll(((ExprCall) e).args);
        else if (e instanceof ExprBadCall)
            out.addAll(((ExprBadCall) e).args);
        else if (e instanceof ExprChoice)
            out.addAll(((ExprChoice) e).choices);
        else if (e instanceof ExprQt) {
            for (Decl d : ((ExprQt) e).decls)
                out.add(d.expr);
            out.add(((ExprQt) e).sub);
        }
        return out;
    }

    private void meanings(Expr e, Source src) {
        Object means = null;
        if (e instanceof ExprCall)
            means = ((ExprCall) e).fun;
        else if (e instanceof ExprUnary && ((ExprUnary) e).op == ExprUnary.Op.NOOP
                 && (((ExprUnary) e).sub instanceof Sig || ((ExprUnary) e).sub instanceof Sig.Field || ((ExprUnary) e).sub instanceof ExprVar))
            means = ((ExprUnary) e).sub;
        if (means != null && Source.known(e.pos) && e.pos.filename.equals(src.path))
            src.meaning.computeIfAbsent(Source.key(src.range(e.pos)), k -> new LinkedHashSet<>()).add(means);
        for (Expr child : children(e))  // the body of a call, a signature or a field is not a child
            meanings(child, src);
    }

    private static String base(String label) {
        return label.substring(label.lastIndexOf('/') + 1).replace("@", "");
    }

    /** Words of Alloy's grammar that stand for a set or relation and can never be declared. */
    private static final Set<String> BUILTIN = Set.of("univ", "none", "iden", "Int", "int", "String", "steps");

    /** What the name at a range refers to: indexes into targets; empty when Alloy's tree does not say. */
    private List<Integer> refer(ExprVar name, int[] at, Source src) {
        String label = base(name.label);
        List<Integer> out = new ArrayList<>();
        if (BUILTIN.contains(label))
            return List.of(target("builtin", label, null, null, null));
        Set<Object> found = src.meaning.getOrDefault(Source.key(at), Set.of());
        for (Object means : found) {
            Object[] t = describe(means);
            // in a signature's fact a field `f` is `this.f`, and Alloy puts both names at the same place
            if (label.equals(base((String) t[1])) || label.equals("this"))
                addNew(out, target((String) t[0], (String) t[1], (Pos) t[2], (Boolean) t[3], null));
        }
        if (out.isEmpty() && found.size() == 1 && found.iterator().next() instanceof Sig) {  // a parameter of the module
            Object[] t = describe(found.iterator().next());
            out.add(target((String) t[0], (String) t[1], (Pos) t[2], (Boolean) t[3], null));
        }
        for (Object x : out.isEmpty() ? macroParams : List.of())
            if (((ExprVar) x).label.equals(label))
                out.add(target("var", label, ((ExprVar) x).pos, null, src));
        if (out.isEmpty()) {  // Alloy replaces the use of a macro by its body
            List<Source> order = new ArrayList<>(files);
            order.remove(src);
            order.add(0, src);
            for (Source f : order)
                if (f.raw != null && out.isEmpty())
                    for (Macro m : f.raw.getAllMacros())
                        if (m.name.equals(label))
                            out.add(target("macro", m.name, m.namePos, null, f));
        }
        if (out.isEmpty())
            unresolved.add(obj("file", files.indexOf(src), "at", at, "n", name.label));
        return out;
    }

    private static void addNew(List<Integer> list, int x) {
        if (!list.contains(x))
            list.add(x);
    }

    /** kind, name, position of the declaration, variable or not */
    private static Object[] describe(Object means) {
        if (means instanceof Func)
            return new Object[] {((Func) means).isPred ? "pred" : "fun", ((Func) means).label, ((Func) means).labelPos, null};
        if (means instanceof Sig.Field)
            return new Object[] {"field", ((Sig.Field) means).label, ((Sig.Field) means).labelPos, ((Sig.Field) means).isVariable != null};
        if (means instanceof Sig)
            return new Object[] {((Sig) means).builtin ? "builtin" : "sig", ((Sig) means).label,
                                 ((Sig) means).builtin ? null : ((Sig) means).pos, ((Sig) means).isVariable != null};
        return new Object[] {"var", ((ExprVar) means).label, ((ExprVar) means).pos, null};
    }

    private int target(String kind, String name, Pos pos, Boolean var, Source in) {
        Source src = in != null ? in : Source.known(pos) ? sources.get(pos.filename) : null;
        int[] decl = src != null && Source.known(pos) ? src.range(pos) : null;
        Integer file = src == null ? null : files.indexOf(src);
        String key = kind + " " + name + " " + file + " " + Arrays.toString(decl);
        Integer index = targetOf.get(key);
        if (index == null) {
            targetOf.put(key, index = targets.size());
            targets.add(obj("kind", kind, "name", name, "file", file, "para", decl == null ? null : declared.get(file + ":" + decl[0]),
                            "decl", decl, "var", var));
        }
        return index;
    }

    // ---------------------------------------------------------------- the grammar's tree: structure and positions

    private List<ExprVar>        macroParams = List.of();     // of the macro whose body is being written

    private final List<Runnable> bodies = new ArrayList<>();  // bodies are written when every paragraph has its number

    /** Lists the paragraphs of a file in source order. */
    private void outline(Source src) throws Exception {
        List<Object[]> found = new ArrayList<>();  // [start, paragraph, names declared, body]
        int file = files.indexOf(src);
        CompModule m = src.raw;
        for (CompModule.Open o : m.getOpens())
            if (Source.known(o.pos) && src.word(src.from(src.range(o.pos)[0])).equals("open")) {
                Integer opens = null;
                for (CompModule r : world.getAllReachableModules())
                    if (r.pos().filename.equals(src.path))
                        for (CompModule.Open x : r.getOpens())
                            if (x.pos != null && x.pos.y == o.pos.y && x.pos.x == o.pos.x && x.getRealModule() != null)
                                opens = files.indexOf(sources.get(x.getRealModule().pos().filename));
                add(found, src, "open", null, o.pos, null, obj("module", o.filename, "alias", o.alias, "opens", opens), null);
            }
        Map<Sig,List<Decl>> fieldsOf = hidden(m, "old2fields");
        Map<Sig,Expr> factOf = hidden(m, "old2appendedfacts");
        for (Sig s : m.getAllSigs()) {
            if (!Source.known(s.pos))
                continue;
            List<Map<String,Object>> fields = new ArrayList<>();
            List<Expr> bounds = new ArrayList<>();
            if (fieldsOf.get(s) != null)
                for (Decl d : fieldsOf.get(s))
                    for (ExprHasName n : d.names) {
                        fields.add(obj("name", n.label, "at", src.range(n.pos), "var", d.isVar != null));
                        bounds.add(d.expr);
                    }
            Map<String,Object> sig = add(found, src, s.isEnum != null ? "enum" : "sig", s.label, s.pos, s.pos,
                                         obj("fields", fields, "var", s.isVariable != null, "private", s.isPrivate != null), null);
            bodies.add(() -> {
                for (int i = 0; i < fields.size(); i++)
                    fields.get(i).put("bound", node(bounds.get(i), src));
            });
            Expr fact = factOf.get(s);
            if (fact != null && src.word(src.from(src.range(fact.span())[0])).equals("{"))
                add(found, src, "sigfact", s.label, fact.span(), null, obj("sig", sig), fact);
        }
        for (Func f : m.getAllFunc())
            if (Source.known(f.labelPos)) {
                List<Map<String,Object>> params = new ArrayList<>();
                Map<String,Object> p = add(found, src, f.isPred ? "pred" : "fun", f.label, f.pos, f.labelPos,
                                           obj("private", f.isPrivate != null, "params", params), f.getBody());
                bodies.add(() -> {
                    for (Decl d : f.decls)
                        for (ExprHasName n : d.names)
                            params.add(obj("n", n.label, "at", src.range(n.pos), "bound", node(d.expr, src)));
                    if (!f.isPred)
                        p.put("returns", node(f.returnDecl, src));
                });
            }
        for (Macro x : m.getAllMacros()) {
            List<Object> params = new ArrayList<>();
            List<ExprVar> names = hidden(x, "params");
            for (ExprVar n : names)
                params.add(obj("n", n.label, "at", src.range(n.pos)));
            Field isPrivate = Macro.class.getDeclaredField("isPrivate");
            isPrivate.setAccessible(true);
            Map<String,Object> p = add(found, src, "macro", x.name, x.pos, x.namePos,
                                       obj("private", isPrivate.get(x) != null, "params", params), null);
            bodies.add(() -> {
                macroParams = names;  // Alloy puts the arguments in their place
                p.put("body", node(x.body, src));
                macroParams = List.of();
            });
        }
        for (Pair<String,Expr> f : m.getAllFacts())
            add(found, src, "fact", f.a.startsWith("fact$") ? null : unquoted(f.a), f.b.pos, null, obj(), ((ExprUnary) f.b).sub);
        for (Assert a : m.getAllAssertions())
            if (!a.label.startsWith("check$"))  // the block of a command: written there
                add(found, src, "assert", a.label.startsWith("assert$") ? null : unquoted(a.label), a.pos, a.labelPos, obj(),
                    ((ExprUnary) a.expr).sub);
        found.sort(Comparator.comparingInt(x -> (Integer) x[0]));
        for (Object[] x : found) {
            @SuppressWarnings("unchecked") Map<String,Object> p = (Map<String,Object>) x[1];
            p.put("id", paragraphs.size());
            p.put("file", file);
            if (x[2] != null)
                declared.put(file + ":" + ((int[]) x[2])[0], paragraphs.size());
            if (p.get("fields") != null)
                for (Object f : (List<?>) p.get("fields"))
                    declared.put(file + ":" + ((int[]) ((Map<?,?>) f).get("at"))[0], paragraphs.size());
            paragraphs.add(p);
        }
    }

    private Map<String,Object> add(List<Object[]> found, Source src, String kind, String name, Pos pos, Pos label,
                                   Map<String,Object> more, Expr body) {
        int[] at = src.range(pos), nameAt = Source.known(label) ? src.range(label) : null;
        Map<String,Object> p = obj("id", null, "file", null, "kind", kind, "name", name, "at", at);
        if (nameAt != null && label != pos)
            p.put("name_at", nameAt);
        p.putAll(more);
        if (body != null)
            bodies.add(() -> p.put("body", node(body, src)));
        found.add(new Object[] {at[0], p, nameAt});
        return p;
    }

    /** A fact or an assert may be named by a string. */
    private static String unquoted(String name) {
        return name.startsWith("\"") ? name.substring(1, name.length() - 1) : name;
    }

    /** A private member that no public method shows before type checking; a JAR without it fails here. */
    @SuppressWarnings("unchecked")
    private static <T> T hidden(Object owner, String field) throws Exception {
        Field f = owner.getClass().getDeclaredField(field);
        f.setAccessible(true);
        return (T) f.get(owner);
    }

    private Map<String,Object> node(Expr e, Source src) {
        Map<String,Object> n = obj("c", e.getClass().getSimpleName());
        Enum<?> op = e instanceof ExprUnary ? ((ExprUnary) e).op : e instanceof ExprBinary ? ((ExprBinary) e).op
                : e instanceof ExprList ? ((ExprList) e).op : e instanceof ExprQt ? ((ExprQt) e).op
                : e instanceof ExprConstant ? ((ExprConstant) e).op : null;
        if (op != null)
            n.put("op", op.name());
        boolean implicit = op == ExprList.Op.AND && !Source.known(e.pos);
        boolean seq = op == ExprUnary.Op.AFTER && src.word(src.from(src.range(e.pos)[0])).equals(";");
        boolean inner = e instanceof ExprLet && !src.word(src.from(src.range(((ExprLet) e).var.pos)[0]) - 1).equals("let");
        if (implicit)
            n.put("implicit", true);
        else if (seq)
            n.put("seq", true);
        else if (!inner && Source.known(e.span())) {
            int[] at = src.extent(e), raw = src.range(e.span());
            n.put("at", at);
            if (!Arrays.equals(at, raw))
                n.put("raw", raw);
            if (op == ExprUnary.Op.NOOP && src.word(src.from(at[0])).equals("{"))
                n.put("block", true);
        }
        if (e instanceof ExprVar) {
            n.put("n", ((ExprVar) e).label);
            n.put("to", refer((ExprVar) e, src.range(e.pos), src));
        } else if (op == ExprConstant.Op.NUMBER)
            n.put("v", ((ExprConstant) e).num);
        else if (op == ExprConstant.Op.STRING)
            n.put("s", ((ExprConstant) e).string);
        else if (e instanceof ExprQt) {
            List<Object> decls = new ArrayList<>();
            for (Decl d : ((ExprQt) e).decls) {
                List<Object> names = new ArrayList<>();
                for (ExprHasName x : d.names)
                    names.add(obj("n", x.label, "at", src.range(x.pos)));
                decls.add(obj("names", names, "disj", d.disjoint != null, "bound", node(d.expr, src)));
            }
            n.put("decls", decls);
            n.put("kids", List.of(node(((ExprQt) e).sub, src)));
            return n;
        } else if (e instanceof ExprLet)
            n.put("let", obj("n", ((ExprLet) e).var.label, "at", src.range(((ExprLet) e).var.pos)));
        List<Object> kids = new ArrayList<>();
        for (Expr child : children(e))
            kids.add(node(child, src));
        if (!kids.isEmpty())
            n.put("kids", kids);
        return n;
    }

    // ---------------------------------------------------------------- commands

    private List<Object> commands() {
        List<Object> out = new ArrayList<>();
        Source src = files.get(0);
        List<Command> raw = src.raw.getAllCommands(), typed = world.getAllCommands();
        for (int i = 0; i < raw.size(); i++)
            if (Source.known(raw.get(i).pos))  // a model without commands gets a default one with no position
                command(raw.get(i), typed.get(i), src, out);
        return out;
    }

    /** Writes a command after those it follows (`run a => run b`); returns its index. */
    private int command(Command raw, Command typed, Source src, List<Object> out) {
        Integer follows = raw.parent == null ? null : command(raw.parent, typed.parent, src, out);
        int[] at = src.range(raw.pos), target = src.range(raw.nameExpr.span());
        boolean block = src.word(src.from(target[0])).equals("{");
        Integer para = null;
        Object clause = block ? null : typed.nameExpr.referenced();
        Pos label = clause instanceof Func ? ((Func) clause).labelPos : clause instanceof Assert ? ((Assert) clause).labelPos : null;
        if (Source.known(label) && sources.get(label.filename).raw != null)
            para = declared.get(files.indexOf(sources.get(label.filename)) + ":" + sources.get(label.filename).range(label)[0]);
        List<Object> sigs = new ArrayList<>();
        for (CommandScope s : typed.scope)
            sigs.add(obj("sig", s.sig.label, "exact", s.isExact, "from", s.startingScope, "to", s.endingScope));
        Map<String,Object> c = obj("index", out.size(), "file", 0, "kind", raw.check ? "check" : "run", "label", raw.label,
                                   "labelled", src.word(src.from(at[0]) + 1).equals(":"), "target",
                                   block ? obj("block", true) : obj("para", para));
        if (block)
            c.put("body", node(raw.nameExpr, src));
        c.putAll(obj("at", at, "target_at", target, "scope_at", new int[] {target[1], Math.max(target[1], at[1])}, "scope",
                     obj("overall", typed.overall, "bitwidth", typed.bitwidth, "maxseq", typed.maxseq, "steps",
                         new int[] {typed.minprefix, typed.maxprefix}, "sigs", sigs),
                     "expect", raw.expects < 0 ? null : raw.expects, "follows", follows));
        out.add(c);
        return out.size() - 1;
    }

    // ---------------------------------------------------------------- JSON

    private static Map<String,Object> obj(Object... pairs) {
        Map<String,Object> m = new LinkedHashMap<>();
        for (int i = 0; i < pairs.length; i += 2)
            m.put((String) pairs[i], pairs[i + 1]);
        return m;
    }

    private static String hex(byte[] data) throws Exception {
        StringBuilder sb = new StringBuilder();
        for (byte b : MessageDigest.getInstance("SHA-256").digest(data))
            sb.append(String.format("%02x", b));
        return sb.toString();
    }

    private static String json(Object o) {
        StringBuilder sb = new StringBuilder();
        write(o, sb);
        return sb.toString();
    }

    private static void write(Object o, StringBuilder sb) {
        if (o instanceof Map) {
            String sep = "{";
            for (Map.Entry<?,?> e : ((Map<?,?>) o).entrySet()) {
                sb.append(sep);
                write(e.getKey(), sb);
                sb.append(": ");
                // the signature of a sigfact is given as the paragraph itself, until that has its number
                write(e.getKey().equals("sig") && e.getValue() instanceof Map ? ((Map<?,?>) e.getValue()).get("id") : e.getValue(), sb);
                sep = ", ";
            }
            sb.append(sep.equals("{") ? "{}" : "}");
        } else if (o instanceof Iterable) {
            String sep = "";
            sb.append('[');
            for (Object x : (Iterable<?>) o) {
                sb.append(sep);
                write(x, sb);
                sep = ", ";
            }
            sb.append(']');
        } else if (o instanceof int[]) {
            sb.append(Arrays.toString((int[]) o));
        } else if (o instanceof int[][]) {
            sb.append(Arrays.deepToString((int[][]) o));
        } else if (o instanceof String) {
            sb.append('"');
            for (char c : ((String) o).toCharArray())
                if (c == '"' || c == '\\')
                    sb.append('\\').append(c);
                else if (c < 0x20 || c > 0x7e)
                    sb.append(String.format("\\u%04x", (int) c));
                else
                    sb.append(c);
            sb.append('"');
        } else
            sb.append(o);  // a number, a truth value or null
    }
}
