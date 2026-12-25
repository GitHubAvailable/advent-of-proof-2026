# Day 5: The Diagonal Halting Problem

Challenge: [Open in Playground](https://live.lean-lang.org/#codez=JYOwJgrgxgLsBuBTABAYQPYFsAOyAUgjcDIBcyAKgJ7aICUyA7gBaIBOiAUMsgD7KMCGAGxglkRQEmEaLLgKceyQenS5SGHGPbsAtFuQBBZFGkQY%2FOOhDIABlCvJgAZ2QAiMIgBmoRGGT9wyRABHCCFkGHRnawAPOyZES2ARAWEnekTGMOZkeCEIFCsY9n4AI2K2eGQAEQ8AUUDkAG8iUkpqAF98KFE1GTo8KNECOlIABRZlEgBeQ2RpnoA6ZJEozR19Q2NTcwSnVw8vMEi4hJFHZDdPEG9ffyCQwTD0ZAcsfMKSssQK6svrvExutJkAA5MzDZBjCbEaaAYCJkANSKCYAAaKq1eoAlbaXQGIw4ExmYAWey7CDgfZXQ4MZgnEnIEDoEQXA43Hx3ULhG4UaJWIqlcrIACq5N%2BPn%2BgPUSPBkJU00AAETw0RI1EAGrR7jqyExq10AHUUPwHA4IJgDZYvrlCcT3GTYESQEUokSARaHoizMhJEjPVJJWZNKBIHakFUsEqPV6IxDxrg4mw5Lx%2BFAoIhsCIGgMUO6YB1SD8WXhXQF4XRJJUwygsR8BTUQCbWGZEE5C%2BGYH0DNmfTLpTGpnIFZZs6jyy76chACmE6wdfM%2BFQAEkIYM2syCwaIZVN1QWiyhaJpq19kAAZJTYZetntQ6bC5mU%2FA7gI0TTY5AAKnfH4%2FaDneiPR5qwIAOI1MgABCNSAQAksCADKb6fp%2BOrIAAjPMyAwYw6D0JkHr8MgNogHaxJQH4DIiMUjIZEsrIKKe7AwMw6BsACSwAPp%2BGArGKMorHuEIDgoC22bgguKTFpIJ7KE4KCSAAYvxWbTHILwsCwFBIQATGhGFYThIhCA8BFESA0npKwfCLsgTG0co9GMcxFnCKxTFcae94XqIolLsWgAURMep7SZuylMWpSEAMzaZh2EMR6DGsCgZwMtYiB2DFIjxPWLCNk4ViSWevJxUxiAAjAEAsKAADm7nCaIaq1pl2XFnlTjQsFqnqS%2BCGft%2Bv7%2FkBIEAZUcFdV%2BOjPmsNRRDAWVao25VCKQlyOIwlWZCgRggFcxmPGtyBkm4UDAGAJTAIIiTcug7iOXAIAVUh%2BYgKteLYIIxXxOlUQvcAh0wII3J4GkDHINg5WmjtYCODdFUQMt%2BHjCVWRjIgggQG4T4zgKPSvaaIAwAA5PgIytl2Mbgt6kgbtC%2BFkmOkwAHzIGqRPTmsOlpLdenWM1dhnHFGw4Nj71WVdVheQ4BX2cV9KMqxbHcbgDQrkiua%2Bi9b24wTYvif5UnFq1XAEXwiqMAM9NG4AF%2BRRKiJuAJfkmiFQ58usWRsuWYrrYq812tY%2Br%2BPIFrilyIbjAPBkZtsRxrk8XxggCcWVGCPbksAk7wDuO4zsy9R7vZirPs437AcTjrZ565Mcjmy7cunqiTtV4udsvgYDtS6A%2FPYASxSneda1MdyDj8BQThpb4wNsBDJEwGaPiJE4z2C7jvhsIY8yIPML6IFESa%2Fdyxy7SD3jfY2dIHUdJSvdpoAplZZUbBDHPMMvZzKPwwSIKi9DrX4YT8AA1hwaw%2BYOC2L7XwTg8K3kSPaYWLhT7HWKK9ZwxB2AXDRIdeBr0CZ4CJp2CmpN1y9n1vgOE79kD1VNFlKegURh0EAORExCAionIQ2KhxY8D53egTGh6M1gYEIije%2BVUR58yWKtEG6AEGtycGRc4iB0Hn1IRABwq0R65QCjzaRjIV5rzsogIqJUyqVV4hAQQbpGZoLPpIzWi4WrTGKOpLgoBppPHNqxVEpC5zxDtlwTe28wiGI5oJQ2lgzZ4E8ZYEANB5jTT8E4VO6dM4wFdsIJ8QA) | [Lean Template](https://typesig.tardis.ac/aop-2026/api/templates/5/lean)

## Description

*Problem Credits: Codrin Iftode, Radboud University*

*NOTE : To maintain some parity in the difficulties of solving this problem in either language, Lean solutions that use `grind` or similar earn only 10% of the points on this problem.*

In this challenge, you will complete a proof of the undecidability of the halting problem.

In computability theory, one looks at a subset of **partial** functions $\mathbb{N}⇀\mathbb{N}$, which we call *partial computable* (p.c.) functions. For example, we could look at the functions implementable by a Turing machine, or those definable in the lambda calculus. One defines a way to code p.c. functions as natural numbers, and an evaluation function $\mathbb{N}⇀\mathbb{N}$ which applies the function coded by its first input to its second input. For simplicity, we assume a 'suitable' coding and an evaluation function **eval** exist, and work with natural numbers directly, thinking of them as codes for p.c. functions. The exact nature of the coding is not important here.

We are interested in predicates over natural numbers. Here are two such predicates (note that **eval** is a partial function):

+ e *halts* iff **eval** e e is defined
+ e *loops* iff **eval** e e is undefined

As a corollary, the halting problem is not decidable. If it was, then both 'halts' and its complement would be c.e., by a result in computability theory. But we know that 'loops' is the complement of 'halts' and 'loops' is not c.e., so we have a contradiction. This corollary is included as extra material, but it is not part of the challenge.

Notes about the formalisation:

+ the `Comp` type is the `Maybe` type from functional programming. It represents partial computations.
+ computably enumerable predicates are defined using the `dom` / `Dom` type. The type is indexed by the natural number `e` coding the p.c. function whose domain we consider.

---

In tasks 1 and 2, you will show that the two predicates above are complements of each other in the natural numbers. For task 3, we call a predicate *computably enumerable (c.e.)* if it is the domain of some p.c. function. The predicate 'loops' is **not** c.e, and you will prove this result in task 3.

## Hints

1. Look up Barber's paradox, or Russell's paradox. The proof here uses a very similar argument, replacing 'shaving' with the evaluation function.
2. Show that assuming e enumerates loops, if e halts then it loops, and if it loops then it halts. Hence we have a logical contradiction.

## Proof Strategy

Halt and loop being mutually exclusive (`halt_and_loop_false`) follows naturally from definitions `Defined` and `Undefined`. A function can either halt or loop (`halt_or_loop`) can be shown by conditioning whether the program halts on a particular value `x`.

For `turing`, one could use proof by contradiction and consider `Dom e e`. `Loop e` being enumerable would an equivalence between `Dom e e` and `Loop e`. One could condition on `Dom e e` and derive contradiction in both cases. If `Dom e e`, one could prove `e` halts, which contradicts with `e` loops; if not, by contraposition, one could show `¬Loops e` and eventually `Dom e e`.

## Lean Techniques

Use `by_cases` to proof by cases based on current condition. `rename_i` can name the last `n` inaccessible variables and hypotheses for later use. `Defined` can be derived from `Dom` using `cases` as `Dom.accept` only takes a defined instance.

## Solution

See [day5_diagonal_halting.lean](../src/day5_diagonal_halting.lean).
