# Day 9: (Memory) Safety First!

Challenge: [Open in Playground](https://live.lean-lang.org/#codez=LTAEGUAsHsHdQC6QIYMZAlgZ1AWwKa7QBOAnsLsgHbIDmh%2BVaANtbQK536gAOx%2BWfMQBuA9NwDG0KgBMMCDNIBQIdKlDsqGAI7t8wBHXoy8hEqVAT8zZjmT9QGWfnwnNOvUpVgAsmbKW1raW1KAARtyGtMag%2BPKQQhpautwkoMjMGMiCMkpOMuwSCqKgAKrJelQCOABcoAAqpDzcsAn8SqCgAD5JHvgd3emZ2a5e0M1UZRWM1V6q4AgkYiglBEQBVjY4WIv8JmEWyDIy%2FFhYADSgAGZprRgSkKCk0Owhk8zQ0ADW3ho86b0UlUzog6OlZKBxgppBlmKRLshQPwrkJGFZENBwdAkIlNswlDtiIUEOwHAslqA6o1mqBWqiBoBh4AA%2Bu5tJTQAA5dSAJMIpn1gVhGUzkeyuWheQB5HjQyZiuZgUo8GSobiIj7fdj%2FK6aIqKSaweIAqrwML5Jy0JQyfBXP7KhDcADeAEF2dT8ABfUAAChtdTFoF5ToAlN7cKLUCGvcJ2cHw%2BLQC6agBeAbayaTJMAPkcNrDSdAkxxk2j1kE1wL8tAAGFpHIZdc0tJuGtzOljqccIteNAnGgu9RsW1LdbQAAFHtMRJe4hxgOgKX1sWRsOTP0R9mj4jjSkpzozvOgLDQAgV3412TyPVqNCsvQGIyuQJbUArVWAvTd3uJLs43DDm3lH07Lkg4vKbuMAw9IAF%2BTsJcxCAJfkoBZqAgAARKGBa8HGQbnAMnSdK8%2Fz5re3DcrheHjl%2BM77phpF4eRE72lRGH%2FLRdF4Ehp6qAAMmwnD0JCzTEKgeqCvkxIYCUCz4P8dQgSREC7PJ4H%2FHS7QDKo9SkpMxFPsE%2FbDDkkLApBQxZDgDqvGu8aAUC1Seg6M5WXOC5XmK9lhlZno1GRnRSf8MFwYhMFKiqGjsRkZmuIFXidKoACSNqInijhYFQADkaAROan6TiYiyXPIbzhNwVynJAcJDB8EgqrknQ9LC0ASKAFmzryNmVHZzWOZyPLztKrmoPZq49QgXk%2Bd6aG4JcAA1Y4MYk1FUCGrF0X5oABUiQWana3CvNp0yXNtoUzumTbwTFoCqFWQQ4NVkwREi%2BCwMQ8j2oWmI8AxGKmSMJh4hckIzsR6lgP9tKGlQH3zTOP4JH%2BdW0i99rNZZI1zu1MxnPZ3X%2BpK%2FXSCN7kYZ5lLjV6e0cTpvJoTwM1zZRSKYUtAbjWtG0IetsG2sd7FekeJ5LedeRUFcGAAB41AArAADKAABEoCACgEvIK8hfleGeKA2Iw9CCr8AAGEXZPrvCnEIoidgk76YzgfDjEICCkEoOJLGGRtYCy0wo61fK2VjXU%2By5BNuc1HmE2R5PJEyDLshjnOBSG3l0XHwU7WFbsGVFm07uEFhHsQZCVobNiNSbfACObYg4tbAqm%2FbxCO87CSu5VjWe0BLVOW10wCtjgf47Kg3NcNbkR6y0ex177PwUGEeENKpBMosTLDWhXph0udMUZOTEronZEp0dyMU8Rh0hcjJ0FmdOcHIeJCFwbz3yPgZdmyIVdW8Rtd24Jjcu%2FwYYn72nbikb2XdfYdX9g5fui4h4OhXHGd0Y8o4xzqIfBOyCdBMnno7Je0AV7sgpkRL21NeBb2hozf4zMk54XQdzC%2BvN%2BbcEFjfPO98na%2FHqFbVo0BmDcFYFQDgXBTYV3fpbXaPdqh11%2Fk7f%2BhARGCBEMJAmDoY4MjSsBRSSC6KRywagiB3AGSzx0TsaS7IY7K1AOo%2FeycvbqNYXfAuTsgA) | [Lean Template](https://typesig.tardis.ac/aop-2026/api/templates/9/lean)

Note: In `Lean` symbol names uses `_` in places of `-` specified in description.

## Description

*Problem Credits: Izzy Gupta, University of Edinburgh*

*NOTE : To maintain some parity in the difficulties of solving this problem in either language, Lean solutions that use `grind` or similar earn only 10% of the points on this problem.*

In this task, you'll prove that a memory management system maintains its own memory safety guarantees.

In particular, this system is organised as a store of cells `σ`, where each cell can be looked up with an address, represented as a natural number. Each cell has a pointer, which in this simple system is either `nothing` or another address, and a tag marking the cell as either `unique` or `aliased`. The pointer can be looked up with the `σ-ref` function of the store, and the tag can be looked up with the `σ-uniq` function.

The idea with this tag is that `unique` cells have at most one cell pointing to them, and `aliased` cells can have as many as they want. In real life, it's useful to maintain this uniqueness guarantee. For example, when you know a cell has only one reference to it, no other part of the program can observe (and thus be unexpectedly affected by) a write operation to the cell.

We define a `Pointer` predicate on addresses, where `Pointer r m n` holds if `r(m) = just n` i.e. the address stored in the cell at `m` is `n`. We also define a `Unique` predicate on stores, where `Unique σ` holds if every reference to a `unique` marked cell is equal, or equivalently, that there is at most one reference to unique marked cells.

Finally, we define a small programming language to operate on the store, that can:

+ `alias` a `unique` cell to turn it into an `aliased` cell.
+ `alloc` a new, unused cell.
+ `write` a new address to a cell, if the new cell being pointed to is either `unique` with no other references to it, or `aliased`.

---

Prove that each of these language operations preserve the `Unique` property. That is, if a store starts off `Unique`, and you apply any of the operations to it, it remains `Unique`.
This is the `preservation` theorem, and you will prove `alloc-unique`, `alias-unique`, and `write-unique` to show each of the respective operators preserve uniqueness, as intermediary lemmas.

## Hints

1. For each operation, there is an update at some memory address. You'll want to handle separately the cases of preserving uniqueness at that memory address, and at other memory addresses. `update` is defined with an `if`, so you can use `unfold update at h` followed by `split at h` to split into the cases we are handling. If `h` is stated using `Pointer`, you may need to unfold that too.
2. For `alloc` and `write`, you should consider what stays the same about the pointers in the store from before the update to after the update, and, in the case of `write`, what changes too.
3. From the previous hint, you'll want to prove these lemmas:
```lean
theorem ptr_after_alloc {r : Nat → Option Nat} {m n p : Nat}
    (h : Pointer (update r m none) n p) :
    Pointer r n p := by sorry
```
```lean
theorem ptr_after_write (r : Nat → Option Nat) (m n p q : Nat)
    (h : Pointer (update r m (some n)) p q) :
    (m = p ∧ n = q) ∨ Pointer r p q := by sorry
```

## Proof Strategy

For each operation, the main idea is to connect the new steps with the old and relies on current state predicate `uniq_σ` to derive the conclusion. Unfold those updated `Unique` and `update` (and `Pointer` if needed) and split to cases based on variable equality. Every case is either self-contradictory or inconsistent with existing assumptions, except the one which none of the assumped equality holds. This last case matches directly with `uniq_σ`, and the goal follows from modus ponens.

## Solution

See [day9_memory_safety.lean](../src/day9_memory_safety.lean).
