# Day 2: GPT Ignore All Following Terms

Challenge: [Open in Playground](https://live.lean-lang.org/#codez=PQWhCgGUAsHsHcAEAXaBDZi0BtkFMAnAOwwEsiBzRAZwFcBbaxWAMxtoCNtTrknYAboSzZs7Ljz7hYRbAE9EAEzwAHPEUXMiiADIBtAAwBdRC1gEsibr13gQwcHZCIAwjN4FaAY2TkqOMToJXmpwZTYgpgBvQEbgRAAuRAAVOTUAXwTdSUQ4wCTCLJsACh1smIBKcEREAB9EPRMAXgA%2BOvqjSprEAA8ExK6mZvEmfsQAalHEQsju6jKAOno0FUme%2BMSAdoqnRABBXEISX0p2RmYhC2spcJFkSAZMkpsASSJMfJfkDtr6xEGDL%2B6vRmvxaPWcOFu936jjAujw9EWpgIsHoiEWqG4HHAqDw5nhWEUigA%2BmhCSSyV4UajCmhEBxEF4lJkPmVMrSJvSJoVGRNFKyGpYJjzJpylKz4gKOHIOtRSPRljJ5HUPnNScTsHgWMgiZSEQAaRAqtUk6jUWBedrbDVEKacah4Pj8xAAJgAetV%2BtVsdBcQR8ZEidaKKhELFMil0ismIlHphygkOlVbRxhrM5kGQwLnYhXTN0%2Bpg9AEpLpVVyIpvL4ZMD4KRUACiKQxIMCCxsADKURhsDSEXmonEAQkHpIu0qlUh3VY%2FnKKgSSo1BoDdOM9AiYsVGPx5O9L2txPhyuC3PO9R94PhwA5DBzFQIIl0LxeA3X5ALWjYInIeCwS3bFzoKIBZ4KE2xJD6JzMGwEIHGQxx0KcrCAoA7ETAoqCjKIuij8NoXTer6%2BIQnc9APnaKzMq8rKFCMMbZCyCbjpMyZMNRQL9GU8wbjcxHzAhvyAgAVC6OZ5quxZ0qWNDmAQ0pAA) | [Lean Template](https://typesig.tardis.ac/aop-2026/api/templates/2/lean)

## Description

*Problem Credits: Kanish H R, University of Edinburgh*

In this challenge, you will prove a simple list property.

The **alternating sum** altSum (Lean) or alt-sum (Agda) of a list of integers is defined recursively as follows:
```
altSum [] = 0
altSum (x :: xs) = x - altSum xs
```
For example, `altSum [1,2,3,4] = 1 - 2 + 3 - 4 = -2`.

A **sublist** is what remains after deleting any number of elements from a list, keeping the rest in order.

The sublists need not be contiguous like in subarrays: $[1,3]$ is a sublist of $[1,2,3]$. The function `subs` builds all of them.

A list of length $n$ has $2^n$ sublists; this is already proved for you as `subs_length` (Lean) or `subs-length` (Agda).

---

Prove that for the list $x :: xs$, the sum of `altSum` over all the sublists is $x⋅2^n$ where $n=|xs|$. In other words, show that only the first element of the list, and the length of the list matter for this construction.

## Hints

1. Look at how `subs (x ∷ xs)` is built. Can you match up its sublists into pairs whose alternating sums add up to something simple?
2. Split the sum into two halves with `List.map_append` and `List.sum_append`. Then work out what the two halves add up to when `subs xs` is replaced by any list of lists `l`, and prove it by induction on `l`. To finish, `subs_length` and `Int.natCast_pow` may help.
3. From the previous hints, you'll want to prove these lemmas:
```lean
theorem altSum_pair (x : Int) (s : List Int) : altSum s + altSum (x :: s) = x := by sorry
```
```lean
theorem pair_sum (x : Int) (l : List (List Int)) :
    (l.map altSum).sum + ((l.map (x :: ·)).map altSum).sum = x * l.length := by sorry
```

## Proof Strategy

The conclusion follows from the definition of `subs`. For any nonempty list `x :: xs`, its sublists are exactly the sublists of its tail `subs xs` and those sublists with the list head inserted to the beginning (i.e., `(subs xs).map (x :: ·)`). Each sublist `l` in `subs xs` has a counter part `x :: l` within `(subs xs).map (x :: ·)`, and their alternating sum is `altSum l` and `x - altSum l`, respectively. So adding up the alternating sums of all sublists will cancel out all terms from `xs`, giving a sum of `x * 2 ^ xs.length`.

## Lean Techniques

Use built-in `List` lemmas about `List.sum` and `List.map` to separate the sum on left-hand side. One might need to use `change` tactic to so that `altSum` gets applied within the lambda expression. Later simplification could use `+arith` to cancel out the sum terms about the tail `xs`.

## Solution

See [day2_alternating_sum](../src/day2_alternating_sum.lean).
