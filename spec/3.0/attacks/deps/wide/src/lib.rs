//! A type with about two thousand types inside, each of them small. A value has no content.
use std::marker::PhantomData;

pub trait Depth {
    type Parts;
}
/// At a depth, on a way of left and right turns: no two are the same type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct At<Depth, Way>(PhantomData<(Depth, Way)>);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct End;
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Next<D>(PhantomData<D>);
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Left<W>(PhantomData<W>);
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Right<W>(PhantomData<W>);

impl<W> Depth for At<End, W> {
    type Parts = ();
}
impl<D, W> Depth for At<Next<D>, W>
where
    At<D, Left<W>>: Depth,
    At<D, Right<W>>: Depth,
{
    type Parts = Two<Node<At<D, Left<W>>>, Node<At<D, Right<W>>>>;
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Node<P: Depth>(pub P::Parts);
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Two<A, B>(A, B);

type Three<D> = Next<Next<Next<D>>>;
/// The type with all of them, and its one value.
pub type Wide = Node<At<Next<Three<Three<Three<End>>>>, ()>>;

pub trait Only {
    fn only() -> Self;
}
impl Only for () {
    fn only() -> Self {}
}
impl<A: Only, B: Only> Only for Two<A, B> {
    fn only() -> Self {
        Two(A::only(), B::only())
    }
}
impl<P: Depth> Only for Node<P>
where
    P::Parts: Only,
{
    fn only() -> Self {
        Node(P::Parts::only())
    }
}
