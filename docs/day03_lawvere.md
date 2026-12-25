# Day 3: When the Snake Eats Its Own Tail

Challenge: [Open in Playground](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBASQHbBgOgCIEMZbQMQFckBjGYCJOAKAjAFMqjTzK4AKAZUKgCt6ywAG70AlNWoATegDM4AUQAewAM4wVAOUr5gijgEE4ALjgAVAJ4NRxs5frGAvNThwA3nJOHASYRxDAej84QAAiOD1PABpQuEADIjg5RQBfCQBaZLgAYQALLAAbHMYAc3oVCRhM%2Bmh6EDgcrAB3ESh7V0MAIRsLBgSOTMBAghslVXUtJB09Vut2D184H284CZsAGrhuPgFyETjHZzgVaChzUvLK6pIsJBhoN0MTTvpuqZt5%2BdaICBzrExW1%2FkEtjxOFz7KCHahAA) | [Lean Template](https://typesig.tardis.ac/aop-2026/api/templates/3/lean)

## Description

*Problem Credits: Bharat Haria, University of Warwick*

In mathematics, much work is done in categorising objects but we can also work on categorising theorems. Sometimes, the same problem can crop up across many mathematical disciplines and, despite the objects not sharing any apparent structure, they still share the same method of proof. This usually gives rise to a very general result relying on background assumptions often taken for granted.

One example is the method of diagonalisation. In a way, this method applies whenever we wish to prove theorems about objects acting upon themselves in a way that leads to somewhat contradictory behaviour. The only structure relied on by this method are the notions that

+ Maps are themselves objects.
+ Pairs are objects.
+ Maps compose as to produce new maps.

As such the most general domain in which this method is to be applied is that of the cartesian closed category. As such we can state the theorem it proves in terms of cartesian closed categories (roughly).

Given a CCC $\mathcal{C}$ and objects $A$ and $B$ in this, if $f$ is a surjective map from $A$ to the object $B^A$ (the object representing maps $A$ to $B$) then every map from $B$ to itself admits a fixed point. This is Lawvere's Fixed Point Theorem.

---

Your first task is to prove the contrapositive of this specifically in the category\* of Agda `Set`s or Lean `Type`s (which for our purposes here are essentially the same as the category Set). The notions of surjectivity is formalised here as every object in the image having a corresponding point in the pre-image. The notion of a fixed-point function has been formalised for you and the problem statement has been formalised as the object `lawvere`.

Now the choice of calling the method "diagonalisation" is not a misnomer or red herring. Cantor's diagonalisation proving no surjection from $A$ to $\mathcal{P}(A)$ is a consequence of this theorem. Now the difference from how this proof may be traditionally presented is in the formalisation of the Power Set. Here we identify $\mathcal{P}(A)≡A→2$.

## Hints

1. Review the original proof of the halting problem as well as the reasoning for why Russell's Paradox is a paradox.
2. Consider the diagram
   $$
   \begin{CD}
   T \times T @>f>> Y \\
   @A{\triangle}AA @VV{\alpha}V \\
   T @>>g> Y.
   \end{CD}
   $$
   We can note that $f(x,−)$ corresponds to a map $A$ to $B$.
3. Consider $f_A(x)=1$ to denote $x∈A$.

## Proof Strategy

It might be easier to see if we rewrite $B ^ A$ as $B \rightarrow A$ similar to what's given in Lean. The following argument proves the original theorem. It can also be used to prove the contrapositive by deriving a contradiction.

Suppose there is a surjective function $f : A \rightarrow A \rightarrow B$, and let $g : B \rightarrow B$ be arbitrary function. Consider $h : A \rightarrow B := g(f(x)(x))$. Surjectivity suggests
$$
\exists h : A \rightarrow B, \exists a \in A, h = f(a).
$$
This implies
$$f(a)(a) = h(a) = g(f(a)(a)).$$
So $f(a)(a)$ is a fixed point of $g$.

## Lean Techniques

The challenge uses subtype to define `ExistsNonFix`. Constructing an instance requires a function definiton and a proof. One can use `obtain` tactic to separate the variable and the condition from a hypothesis of this type.

Note that the evaluation environment does not support Mathlib. Theorem `Classical.byContradiction` can be applied in place of `by_contra`.

## Solution

See [day3_lawvere.lean](../src/day3_lawvere.lean).
