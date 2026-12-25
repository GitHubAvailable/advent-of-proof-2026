# Day 6: What's the Problem?

Challenge: [Open in Playground](https://live.lean-lang.org/#codez=FAWhAIGUAsHsHdwBdoEMnOgU3AMwK4B2AxkgJayGoA24ADgE6wDmDqAtu2Yc%2BACZZc3MuUrhYucKnDtKqPqAgBndGSVCsSzDlmFYZPjX6DhowuMnTd84IvABRQnwlFSsBltRPtZBuGKUfCIUhErASkgM%2BKT4DDgAYq5I7oCBBOAAXOAAKgCedDgAjODw2HHA4HiwAEYVtRWZufnggEmE2XlY5XjsqHR19eCAAETgAN4AguAAQgC%2BADTgABTjrRMAlC2VNUsbk5243XQA%2Bga1mUNjs109CwACx6NrALzgt3wLuNXg97v7BwHsvacRuMJuAAMJTN4ZT7rVYLXiZEGtUErOZ7K7zXiADCI8I9Lr0sXi8LYwOAALKUfSvaoAKywpCUcyoSFiNBEOX8gWClE83l0lKkAA8KOwwhEojE4mSKQY0g12uAiiUsGUKlk%2BurMokSMkGClOoAe4HVfUB5zmWQAdO8avMLVbPmtWraPqNOoB24CNdRNowuWydmwNByZRq9kwh80kmS2sPmAqhfoW8fuKM6Ho9hptlv2CczV1wawFuNtWck80NBbdgfQwcGQNDkMjMLW82kkZR2RzvRL7tQuPd4akK06qCUSlgxGrZ29C1jDUtHwzdoXzpWK7m6bLuPTRauG861EESAORBEJxr52ncbnmzb6fdBfATwFnQYZGY0EPx4wUMnYZn7bt9xrtmaK9HeuJPnY5JUHwnhaAIQiEFgrxVOyKA4AAEsOADWWDULQ8BkFhZDhJE0TMpKUHyLKbRNIqpQdBUpKpv0jQ4I67TPlgX4TkCPrrExLoVFU3CvDxYyhnMAnrIs%2FGTOADpkjsFT7rgh7HJ6Z7AmGLb2gsWFQlsTGrHMwnePMcQYD24D6U8%2BmoM%2Br7vkcon9D%2BCzsFCAltqZrweRZD4yJ0PkHMOo7jt%2BtYguC7mebp8z6Q2rRGU20BQoiinIjMKbMamPkLHlHlYWsqVPAVbxEOAsYPAAfOAeXxZVxWDnYoJoHhWA8JothUOwmh0KgxA4JRfAAJJKFBlLAAAbqgL6oFU%2B4LKS5iZMNKTNWh7hYB5wUBDwkVhh5q2EOaXkjPpWEAOQGfxJ1GVM2XzACNYCnM%2BlVdZ133sd5plTZZInX913pA82V1HtrCjAwvDzMtv0iTITYEIhAoYHQzUkjACDcLwKBVtYrzI24HhSJKHXOETOpaBiZBTR1yCwOAOSwPgg7wdkUJasTaRKiq2wak8cOkt8VzGk8yN4DID61XDZXhhVVUyyd%2Fn9gWg4VCBzknOLRBYKjeAVR5NUA%2BaL5vmpvki4cfwAjr5iSLwxvI3rGAS0b1Vg%2FlIm%2FJQvDLVLEuK0tJ0qRbkL3vL5jssbcMq7wOQris5pKDknBJ5EXhhOqsOA97oVjlLBzgAcScp5wxIQMNniSnyBhaBI4Dky42ruGE7O168q3SnwPP0Z0aog1K0FjRNBjmmqy22BUhqD6ODAMDknRuhkTxzwvU%2FgPqlYYLP7jrxWQa7%2FPi9DiOBdH%2FvykHkehAnhfJ8VGbTmfiv4Bryf5ND%2FII%2Fd91HB9QNIa3cf7QWmrNMg81Fqw0Zl3PQMoMaV27vXSQTdKat1JjoOQMFgDtywZ5LBvdlQMUUtrKU48rycS%2FIPck5pXQbzyvfDeoctaMIcubFhq894PzqnnM%2B45WGf1HqNcaWDgBAA) | [Lean Template](https://typesig.tardis.ac/aop-2026/api/templates/6/lean)

## Description

*Problem Credits: Izzy Gupta, University of Edinburgh*

*NOTE : To maintain some parity in the difficulties of solving this problem in either language, Lean solutions that use `grind` or similar earn only 10% of the points on this problem.*

In this challenge, you will prove that a monad is a monoid in the category of endofunctors.

In particular, we have a type `Monad`, presented exactly as on the Haskell wiki, with `>>=` (bind) and `return` operations, and their monad laws.

We've also defined `Endofunctors`, which map the category of Agda `Set`s or Lean `Type`s to itself. This comes alongside the standard functor laws that the functor preserves identity morphisms, and composition between morphisms.

Finally, we've defined `Monoid`s on `Endofunctor`s with a `μ` operation and an `η` operation. These have conditions that show that `μ` and `η` are natural transformations, namely:

+ For any $f:A→B$,
  - For $μ$: Applying $T(Tf)$ to $T(TA)$ to get $T(TB)$, and then reducing it to $TB$ with $μ$ is the same as reducing it first with $μ$, then applying $Tf$.
  - For $η$: Applying $f$ to $A$ to get $B$, and then $η$ to get $TB$ is the same as applying $η$ first and then $Tf$.

There are also monoid conditions for $μ$ and $η$, namely:

+ Associativity: Reducing the two outer layers of $T(T(TA))$ by applying$μ$ at $TA$ and then $A$ to get $TA$ is the same as reducing the inner layer with $Tμ$ and then the outer layer with $μ$.
+ Left unit: Starting with $TA$, applying $η$ to get $T(TA)$ and then $μ$ gets you the same $TA$.
+ Right unit: Starting with $TA$, applying $Tη$ to the inside $A$ to get $T(TA)$ and then reducing with $μ$ gets you the same $TA$.

---

Your first task is to show that the given definition of a monad also satisfies the definition of a monoid by coming up with what $μ$ and $η$ are, and then proving the naturality and monoid conditions. The endofunctor $T$, along with proof that it's an endofunctor, is given for you.

Your second task is to prove the converse inclusion, that the monoid definition satisfies the monad definition by coming up with `>>=` and `return`, and then proving the monad laws.

## Hints

1. To figure out what `μ` in the monoid is, note that bind takes in an `M A` and applies its function to `A`. What if you have it take in `M (M A)`?
2. The `μ_nat`, `assoc` and `right_unit` proofs of `MonadIsMonoid` are best done as a chain of equalities joined with `symm` and `trans`. Start off the chain with `Mn.bind_assoc`, and see where you get from there. You may prefer building these as terms rather than with `rw`, since the goals are stated using `(T Mn).fob`, which `rw` may not recognise as `Mn.M`.
3. To figure out `bind` in `MonoidIsMonad`, what map can we apply to `fmap` to then get the result we want by applying `μ`?
4. `congrFun` and `fmap_comp` are your best friends when proving `bind_assoc` for `MonoidIsMonad`. `fmap_comp` lets you reduce down all of the `fmap`s in the expression, and `congrFun` lets you `apply fmap_comp`, even when `m` is being applied.

## Proof Strategy

`monoid.μ` requires a signature `T.fob (T.fob A) → T.fob A`. Notice that the return type of `Mn.bind` is determined by the input function. It follows that this can be constructed by binding the `id` function. `monoid.η`'s signature aligns naturally with `Mn.ret`. The remaining properties can be proved using the given monad properties.

Similarly, `monad.ret` directly follows from `Mo.η`. For `monad.bind`, `Mo.T.fmap` is needed to apply the function on the input, but this gives type `Mo.T.fob (Mo.T.fob B✝)` layer as the input function has type `A✝ → Mo.T.fob B✝`. So one need to wrap `Mo.μ` to remove on layer of `Mo.T.fob`. The rest proofs follow from monoid properties.

## Lean Techniques

For `monoid` proofs, `simp` expects terms of type `Mn.*` instead of `(T Mn).*`. This can be resolved by using `change` to rewrite those statements. `unfold` and `rw` does not seem to work. Like definition `T`, some simple proofs can also be directly completed using constructor without entering tactic mode.

## Solution

See [day6_monad.lean](../src/day6_monad.lean).
