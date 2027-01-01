//! Every construct of the compiled form, by exhaustive match: if the compiler gains or loses a
//! variant, this file does not compile, and COVERAGE.md has to be looked at again.
use rustc_middle::mir::{AggregateKind, AssertKind, BinOp, CastKind, NonDivergingIntrinsic, Operand};
use rustc_middle::mir::{ProjectionElem, RuntimeChecks, Rvalue, StatementKind, TerminatorKind, UnOp};
use rustc_middle::ty::TyKind;
use rustc_middle::ty::adjustment::PointerCoercion;

macro_rules! variants {
    ($name:ident, $list:ident, $ty:ty, $($pat:pat => $text:literal),+ $(,)?) => {
        pub const $list: &[&str] = &[$($text),+];
        #[deny(unreachable_patterns)]
        #[allow(dead_code)] // most are here only to be exhaustive
        pub fn $name(x: &$ty) -> &'static str { match x { $($pat => $text),+ } }
    };
}

variants!(statement, STATEMENTS, StatementKind<'_>,
    StatementKind::Assign(..) => "Assign",
    StatementKind::FakeRead(..) => "FakeRead",
    StatementKind::SetDiscriminant { .. } => "SetDiscriminant",
    StatementKind::StorageLive(..) => "StorageLive",
    StatementKind::StorageDead(..) => "StorageDead",
    StatementKind::PlaceMention(..) => "PlaceMention",
    StatementKind::AscribeUserType(..) => "AscribeUserType",
    StatementKind::Coverage(..) => "Coverage",
    StatementKind::Intrinsic(..) => "Intrinsic",
    StatementKind::ConstEvalCounter => "ConstEvalCounter",
    StatementKind::Nop => "Nop",
    StatementKind::BackwardIncompatibleDropHint { .. } => "BackwardIncompatibleDropHint",
);

variants!(intrinsic, INTRINSICS, NonDivergingIntrinsic<'_>,
    NonDivergingIntrinsic::Assume(..) => "Assume",
    NonDivergingIntrinsic::CopyNonOverlapping(..) => "CopyNonOverlapping",
);

variants!(rvalue, RVALUES, Rvalue<'_>,
    Rvalue::Use(..) => "Use",
    Rvalue::Repeat(..) => "Repeat",
    Rvalue::Ref(..) => "Ref",
    Rvalue::ThreadLocalRef(..) => "ThreadLocalRef",
    Rvalue::RawPtr(..) => "RawPtr",
    Rvalue::Cast(..) => "Cast",
    Rvalue::BinaryOp(..) => "BinaryOp",
    Rvalue::UnaryOp(..) => "UnaryOp",
    Rvalue::Discriminant(..) => "Discriminant",
    Rvalue::Aggregate(..) => "Aggregate",
    Rvalue::CopyForDeref(..) => "CopyForDeref",
    Rvalue::WrapUnsafeBinder(..) => "WrapUnsafeBinder",
    Rvalue::Reborrow(..) => "Reborrow",
);

variants!(terminator, TERMINATORS, TerminatorKind<'_>,
    TerminatorKind::Goto { .. } => "Goto",
    TerminatorKind::SwitchInt { .. } => "SwitchInt",
    TerminatorKind::UnwindResume => "UnwindResume",
    TerminatorKind::UnwindTerminate(..) => "UnwindTerminate",
    TerminatorKind::Return => "Return",
    TerminatorKind::Unreachable => "Unreachable",
    TerminatorKind::Drop { .. } => "Drop",
    TerminatorKind::Call { .. } => "Call",
    TerminatorKind::TailCall { .. } => "TailCall",
    TerminatorKind::Assert { .. } => "Assert",
    TerminatorKind::Yield { .. } => "Yield",
    TerminatorKind::CoroutineDrop => "CoroutineDrop",
    TerminatorKind::FalseEdge { .. } => "FalseEdge",
    TerminatorKind::FalseUnwind { .. } => "FalseUnwind",
    TerminatorKind::InlineAsm { .. } => "InlineAsm",
);

variants!(cast, CASTS, CastKind,
    CastKind::PointerExposeProvenance => "PointerExposeProvenance",
    CastKind::PointerWithExposedProvenance => "PointerWithExposedProvenance",
    CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(..), _) => "ReifyFnPointer",
    CastKind::PointerCoercion(PointerCoercion::UnsafeFnPointer, _) => "UnsafeFnPointer",
    CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(..), _) => "ClosureFnPointer",
    CastKind::PointerCoercion(PointerCoercion::MutToConstPointer, _) => "MutToConstPointer",
    CastKind::PointerCoercion(PointerCoercion::ArrayToPointer, _) => "ArrayToPointer",
    CastKind::PointerCoercion(PointerCoercion::Unsize, _) => "Unsize",
    CastKind::IntToInt => "IntToInt",
    CastKind::FloatToInt => "FloatToInt",
    CastKind::FloatToFloat => "FloatToFloat",
    CastKind::IntToFloat => "IntToFloat",
    CastKind::PtrToPtr => "PtrToPtr",
    CastKind::FnPtrToPtr => "FnPtrToPtr",
    CastKind::Transmute => "Transmute",
    CastKind::BoxDerefTransmute => "BoxDerefTransmute",
    CastKind::Subtype => "Subtype",
);

variants!(aggregate, AGGREGATES, AggregateKind<'_>,
    AggregateKind::Array(..) => "Array",
    AggregateKind::Tuple => "Tuple",
    AggregateKind::Adt(..) => "Adt",
    AggregateKind::Closure(..) => "Closure",
    AggregateKind::Coroutine(..) => "Coroutine",
    AggregateKind::CoroutineClosure(..) => "CoroutineClosure",
    AggregateKind::RawPtr(..) => "RawPtr",
);

variants!(binop, BINOPS, BinOp,
    BinOp::Add => "Add", BinOp::AddUnchecked => "AddUnchecked", BinOp::AddWithOverflow => "AddWithOverflow",
    BinOp::Sub => "Sub", BinOp::SubUnchecked => "SubUnchecked", BinOp::SubWithOverflow => "SubWithOverflow",
    BinOp::Mul => "Mul", BinOp::MulUnchecked => "MulUnchecked", BinOp::MulWithOverflow => "MulWithOverflow",
    BinOp::Div => "Div", BinOp::Rem => "Rem",
    BinOp::BitXor => "BitXor", BinOp::BitAnd => "BitAnd", BinOp::BitOr => "BitOr",
    BinOp::Shl => "Shl", BinOp::ShlUnchecked => "ShlUnchecked",
    BinOp::Shr => "Shr", BinOp::ShrUnchecked => "ShrUnchecked",
    BinOp::Eq => "Eq", BinOp::Lt => "Lt", BinOp::Le => "Le", BinOp::Ne => "Ne", BinOp::Ge => "Ge", BinOp::Gt => "Gt",
    BinOp::Cmp => "Cmp", BinOp::Offset => "Offset",
);

variants!(unop, UNOPS, UnOp, UnOp::Not => "Not", UnOp::Neg => "Neg", UnOp::PtrMetadata => "PtrMetadata");

variants!(operand, OPERANDS, Operand<'_>,
    Operand::Copy(..) => "Copy",
    Operand::Move(..) => "Move",
    Operand::Constant(..) => "Constant",
    Operand::RuntimeChecks(RuntimeChecks::UbChecks) => "RuntimeChecks(UbChecks)",
    Operand::RuntimeChecks(RuntimeChecks::ContractChecks) => "RuntimeChecks(ContractChecks)",
    Operand::RuntimeChecks(RuntimeChecks::OverflowChecks) => "RuntimeChecks(OverflowChecks)",
);

#[allow(dead_code)]
pub type Elem<'tcx> = rustc_middle::mir::PlaceElem<'tcx>;
variants!(projection, PROJECTIONS, Elem<'_>,
    ProjectionElem::Deref => "Deref",
    ProjectionElem::Field(..) => "Field",
    ProjectionElem::Index(..) => "Index",
    ProjectionElem::ConstantIndex { .. } => "ConstantIndex",
    ProjectionElem::Subslice { .. } => "Subslice",
    ProjectionElem::Downcast(..) => "Downcast",
    ProjectionElem::OpaqueCast(..) => "OpaqueCast",
    ProjectionElem::UnwrapUnsafeBinder(..) => "UnwrapUnsafeBinder",
    ProjectionElem::PhantomDeref => "PhantomDeref",
);

pub type Assertion<'tcx> = AssertKind<Operand<'tcx>>;
variants!(assertion, ASSERTIONS, Assertion<'_>,
    AssertKind::BoundsCheck { .. } => "BoundsCheck",
    AssertKind::Overflow(..) => "Overflow",
    AssertKind::OverflowNeg(..) => "OverflowNeg",
    AssertKind::DivisionByZero(..) => "DivisionByZero",
    AssertKind::RemainderByZero(..) => "RemainderByZero",
    AssertKind::ResumedAfterReturn(..) => "ResumedAfterReturn",
    AssertKind::ResumedAfterPanic(..) => "ResumedAfterPanic",
    AssertKind::ResumedAfterDrop(..) => "ResumedAfterDrop",
    AssertKind::MisalignedPointerDereference { .. } => "MisalignedPointerDereference",
    AssertKind::NullPointerDereference => "NullPointerDereference",
    AssertKind::NullReferenceConstructed => "NullReferenceConstructed",
    AssertKind::InvalidEnumConstruction(..) => "InvalidEnumConstruction",
);

variants!(ty, TYPES, TyKind<'_>,
    TyKind::Bool => "Bool", TyKind::Char => "Char", TyKind::Int(..) => "Int", TyKind::Uint(..) => "Uint",
    TyKind::Float(..) => "Float", TyKind::Adt(..) => "Adt", TyKind::Foreign(..) => "Foreign", TyKind::Str => "Str",
    TyKind::Array(..) => "Array", TyKind::Pat(..) => "Pat", TyKind::Slice(..) => "Slice",
    TyKind::RawPtr(..) => "RawPtr", TyKind::Ref(..) => "Ref", TyKind::FnDef(..) => "FnDef", TyKind::FnPtr(..) => "FnPtr",
    TyKind::UnsafeBinder(..) => "UnsafeBinder", TyKind::Dynamic(..) => "Dynamic", TyKind::Closure(..) => "Closure",
    TyKind::CoroutineClosure(..) => "CoroutineClosure", TyKind::Coroutine(..) => "Coroutine",
    TyKind::CoroutineWitness(..) => "CoroutineWitness", TyKind::Never => "Never", TyKind::Tuple(..) => "Tuple",
    TyKind::Alias(..) => "Alias", TyKind::Param(..) => "Param", TyKind::Bound(..) => "Bound",
    TyKind::Placeholder(..) => "Placeholder", TyKind::Infer(..) => "Infer", TyKind::Error(..) => "Error",
);

pub const ALL: &[(&str, &[&str])] = &[
    ("StatementKind", STATEMENTS),
    ("NonDivergingIntrinsic", INTRINSICS),
    ("Rvalue", RVALUES),
    ("TerminatorKind", TERMINATORS),
    ("CastKind", CASTS),
    ("AggregateKind", AGGREGATES),
    ("BinOp", BINOPS),
    ("UnOp", UNOPS),
    ("Operand", OPERANDS),
    ("ProjectionElem", PROJECTIONS),
    ("AssertKind", ASSERTIONS),
    ("TyKind", TYPES),
];
