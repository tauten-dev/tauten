//! Which bodies lie on a cycle of calls.

/// For each node of a graph, given by what each leads to: does a path lead from it back to itself? An index without a node leads
/// nowhere. By Tarjan's algorithm, without recursion, since a program chooses how deep this goes.
pub(crate) fn on_a_cycle(next: &[Vec<usize>]) -> Vec<bool> {
    const NEW: usize = usize::MAX;
    let (mut number, mut low) = (vec![NEW; next.len()], vec![0; next.len()]);
    let (mut open, mut stack, mut cyclic) = (vec![false; next.len()], vec![], vec![false; next.len()]);
    let mut count = 0;
    for root in 0..next.len() {
        if number[root] != NEW {
            continue;
        }
        // Each with how many of its edges were followed.
        let mut path = vec![(root, 0)];
        while let Some((n, followed)) = path.last_mut() {
            let n = *n;
            if *followed == 0 {
                (number[n], low[n], open[n]) = (count, count, true);
                count += 1;
                stack.push(n);
            }
            if let Some(m) = next[n].get(*followed).copied() {
                *followed += 1;
                if m >= next.len() {
                    continue;
                }
                cyclic[n] |= m == n;
                if number[m] == NEW {
                    path.push((m, 0));
                } else if open[m] {
                    low[n] = low[n].min(number[m]);
                }
                continue;
            }
            path.pop();
            if let Some((above, _)) = path.last() {
                low[*above] = low[*above].min(low[n]);
            }
            if low[n] == number[n] {
                let from = stack.iter().rposition(|m| *m == n).unwrap_or(0);
                let together = stack.split_off(from);
                for m in &together {
                    open[*m] = false;
                    cyclic[*m] |= together.len() > 1;
                }
            }
        }
    }
    cyclic
}

#[cfg(test)]
mod tests {
    use super::on_a_cycle;

    /// The definition itself: everything that one leads to, until nothing is new.
    fn by_definition(next: &[Vec<usize>]) -> Vec<bool> {
        let back = |n: usize| {
            let (mut seen, mut todo) = (vec![false; next.len()], next[n].clone());
            while let Some(m) = todo.pop() {
                if !std::mem::replace(&mut seen[m], true) {
                    todo.extend(&next[m]);
                }
            }
            seen[n]
        };
        (0..next.len()).map(back).collect()
    }

    #[test]
    fn is_the_definition_on_every_graph_with_four_nodes() {
        for edges in 0..1u32 << 16 {
            let next: Vec<Vec<usize>> = (0..4).map(|n| (0..4).filter(|m| edges >> (n * 4 + m) & 1 == 1).collect()).collect();
            assert_eq!(on_a_cycle(&next), by_definition(&next), "{next:?}");
        }
    }

    #[test]
    fn goes_as_deep_as_the_program() {
        let deep = 1_000_000;
        let next: Vec<Vec<usize>> = (0..deep).map(|n| vec![n + 1]).collect();
        assert!(on_a_cycle(&next).iter().all(|c| !c));
    }
}
