# Day 10: Stairs

Challenge: [Open in Playground](https://live.lean-lang.org/#codez=LTAEGUFMFsEsCdYDsDmoAmkBmzYBdYB7JAZwCgyBjAGwEMSTQB5AB0nloOMYAoAlUAC5QAFQCebAJSgA7gAt2kMqFAAvdoSGg%2By0MUgrhOlbXTpD20ICTCSzeOhoAV2oWBd69opJCeTkSSgAESArBuAG%2FuBoAC8AHzMbBxcpAB06vCEZN6%2BiUHBgJv7ETFx7H7cSfpkyDgAHtSCAGwArEGggHlEzYWsxYkkSaboFUjVtQDsAAzNgAVE7bGdCf49TtQUNPSMUHCIqKD8WuJSoJBVeJBI6IyzJaSW8oq6fQD6q4SUWoAARKC0oABGoC9GADTbT5tL7SNovSIfVrbH7gyR3Mz3SiEaDQCzvT4%2FAFQkFRb7Q2i6VKER5mdFQ7FhAl4wkqRaPBjPN5Qn5%2FbSAnifKag0BTCFQqY8H58%2BEqfT3RYqZmfSm5XlQyG0hzOe76KXCDFaPiArmgPI0okaCXOcky9l60Lyz6QsK6enE01anXyqk20J2lV9dWgTWsp0CmHQyjSSGc%2BU8tphkUI9DGlyOv3YsMg6R8vFR35gwPRsiENgBdYIZAoCggUAAOU4jg4LiQjmgX3Y5GQJF8SEoBmEhc2aEreFkCngShUDsEkNGujVY9AAEYY0JIX3emYPS5p0vFjGGSQmevOMvY09KFvkaiFxX9w9T9BDWlSeY93gUka%2Bqvt7vF%2Fv6UfJ0hIHHzyXcVNzpFUp0%2FJ96XKEcjUlR9nzvEDlWoe5RwgpJ7Q0N8vXg78VxMRE4PQh5NzIAA3WhEFoL5qAMABvARhD2SAAF9QAAbW7YttAAXVLMBwHrPQsFAahYFbYTZEgWAUDkPByEwETqBIIThAAGXE%2Fs3E8FQAB8OJ4qUpUKW09NAKohGEKpGEKCy2mUoTrP45gAk%2BPBqyQQExEIRxfloAJfAAawMNVW0gFg9HgUA8BkdJkHQRxKAIMiDAAWUIFLdgkAwbiHXR9PFMKIq0dKUvy6LYvuIqSoypQyDLAB1aTZPk0AsEIKLIFoSg5EkvAFFAAAresWHIVt4ES9yh1AJqZLk3hGNEbLpFy4c9D%2FKrjmK4Q%2Bw8ewYpJaqds4PaKDIRSpLm%2FseAarRZpaxg%2BGkY7%2BxsDSJNKgw7HK%2B5AXYwyTNycrYEBMoNqO4RoBs2IGrB%2F9qtgeUZGauSZu2RGAGpZ2kKHgdBg7NvCyyHGhmakgJhGkZR%2Ftbp4THQAAJhx8hnIAIQm442o6yhuJkWgxEYPBNBoWAG1AAIioU7BfjEhtGBejx3uupXQE%2B0VQH08ZCnY%2F6%2BLMmcoliHW4cJlgeL1jXxdALGGcN7YeBFuXtgCLGZ0kSQMNoCKeBNiHQAAdvd3QjJD0PraxngHdlr5GCQD3oC97Zycqv3A%2FheqwAAA3QCLboCWBM9AcTooGoXfBcZGrsk2hqBcfqcv5wXhejq3JcBVtKIILYsDSNEEaSc7pZz7ZbuEe75u0Z6L1e6fTrM0ZAXuO28nKmdAURwpYcKrai%2FKl3GfXu2bt9nfEamYfaf3t30et7Gs2PinT%2FlC%2Brbp2%2BmfTweRP0eWZupxhdrTkABfkWBHABCXoUNebUwGgAgbEGcgBL8jOmWAAwnIGutFUB1TLCIAaAARAACr8FELBHDHEFqXHwNdLotWrrXEuDcBbRWbqLL468AiQBSvAMQoASAwCLKgMg9cOowAwCwJEHUhxJRHndf%2Bk9mQ8HzloPskh%2FjBzEWjJRkIHJokjo7GO4t46Jx4JXWht1YDu3PF8HhO54DcOcqAQhxCwH9lqlFFghAGCwBoowpuMtWEMN4b4BA5BhFDjRDnCRLjeBKJelPYeP8rYb22Po2OHtMEoH6lYmxkixBkCAA) | [Lean Template](https://typesig.tardis.ac/aop-2026/api/templates/10/lean)

## Description

*Problem Credits: Kanish H R, University of Edinburgh*

In this challenge, you will prove the correctness of the dynamic programming solution for 'Climbing Stairs'.

You are climbing a staircase of $n$ steps, and each move takes you up either one step or two. How many distinct ways can you climb to the top? For example, there are three ways to climb 3 steps: $1+1+1$, $1+2$ and $2+1$.

The function `climbs` provides the brute force solution, while the `dp` function provides a solution for the same using dynamic programming.

If you have prepared for interviews, you may also recognise the modified version of the problem, where each move has a weight, which may depend on the step it starts from. These weights are given by `W`.

We write $⊠$ to combine the weights of the moves within a climb (`weight`), and $⊞$ to combine the weights of different climbs (`lsum`).

Since this dynamic programming problem is linear, we can exploit the structure of a semiring for the recurrence relation.

In [abstract algebra](https://mathworld.wolfram.com/Semiring.html), a **semiring** is a set $S$ with two binary operators $⊞$ and $⊠$. Here we also require two elements $0,1∈S$ (written `𝟘` and `𝟙` in the code, with the binary operators `⊞` and `⊠`), such that for all $a,b,c∈S$:

+ $(a⊞b)⊞c=a⊞(b⊞c)$
+ $a⊞b=b⊞a$
+ $0⊞a=a$
+ $(a⊠b)⊠c=a⊠(b⊠c)$
+ $1⊠a=a=a⊠1$
+ $0⊠a=0=a⊠0$
+ $a⊠(b⊞c)=(a⊠b)⊞(a⊠c)$
+ $(a⊞b)⊠c=(a⊠c)⊞(b⊠c)$

Distributivity is what make this linear DP valid. Brute force includes the first move's weight in every climb separately, whereas `dp` applies it just once, to the total for the rest of the staircase.

Choosing a different semiring changes the question that `dp` answers. With ordinary addition and multiplication, and every weight equal to 1, it counts the climbs. With minimum as `⊞` and addition as `⊠`, it finds the cheapest climb. For more on this idea, see Stephen Dolan's paper [Fun with Semirings](https://dl.acm.org/doi/10.1145/2500365.2500613).

---

First, prove that `dp` is equivalent to the brute force solution in every semiring. In other words, show that both methods yield the same total weight of all the climbs of $n$ steps, starting from step $i$.
```
dp W n i = lsum (map (weight W i) (climbs n))
```
Then, conclude that with natural numbers and every weight equal to 1 (called `ones`), `dp` counts the climbs:
```
dp ones n i = length (climbs n)
```

## Hints

1. `dp` and `climbs` recurse in the same way. In the `n + 2` case, what do all climbs in each half have in common, and what does `dp` do with it?
2. Prove `dp_correct` with pattern matching similar to the definition of `dp`. This will provide you with the hypothesis for both `n` and `n + 1` case.
3. You may want to know how `lsum` behaves with `++`, and with a weight multiplied into every element:
```lean
theorem lsum_append (xs ys : List R) : lsum (xs ++ ys) = lsum xs ⊞ lsum ys := by sorry
```
```lean
theorem lsum_mul_left {A : Type} (c : R) (xs : List A) (f : A → R) :
    lsum (xs.map fun x => c ⊠ f x) = c ⊠ lsum (xs.map f) := by sorry
```
4. What is the weight of each climb under `ones`? What would the sum yield?

## Proof Strategy

Most functions or type involved in both proofs are defined by cases. So the key here is using induction to split them to cases. All those definitions can be unfolded cleanly under proper case assumptions.

`dp_correct` needs strong induction generalizing `i` with base cases $n=0$, $n=1$, and inductive case $n≥2$. It's helpful to first prove basic properties of `lsum`, particularly:
+ `lsum` of concatenation is the sum of `lsum` on each component (`lsum (a ++ l) = lsum a ⊞ lsum l`);
+ a common factor multiplied to each element of the list can be factored outside of `lsum` (`a ⊠ lsum xs = lsum (xs.map (fun x => a ⊠ x))`, the solution introduces arbitrary function `f` applied on `x` first for easier pattern matching, that is, `a ⊠ lsum (xs.map (fun x => f x)) = lsum (xs.map (fun x => a ⊠ f x))`).

For `dp_count`, one could first prove `weight ones i xs` always returns one for any list of `Move` `xs` and then perform induction on `climbs n`.

## Lean Techniques

In `dp_correct`, unfolding `weight` in for $n≥2$ requires rewriting the lambda expression. Aside from a direct `change`, one could also use `conv` tactic with `rhs` and `args` to navigate over the expression. For a short proof for one-time usage in pattern matching, one could directly send `by ` followed by tactics as an argument to provide the proof without introducing an hypothesis to the proof state.

## Solution

See [day10_stairs.lean](../src/day10_stairs.lean).
