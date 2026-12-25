# Day 8: Hatin' Algebra

Challenge: [Open in Playground](https://live.lean-lang.org/#codez=LTAEGUAsHsHdQG4EMBOBLaBXAzqNA7AF0zUI3zWzIGNQAbaAczVoCtMATRgUwFtuiuGHQ558oABLcAnmXyNQSOjwBGKJNgBQmkKAAqkbqGgAHburLR8uatH6gAZmhRUANKGzRQhSEkLfDRQAPDF4bJHEVIyo%2FblFYUkhQfGhCP3JNajoNXAB5MwtyXAAKAEFQAC59aTMASlBYQxRuTVBQKIZ4NqrywCTCUD7QAAUUU1bQfm5%2FHtB%2BwdLx1mgCSoHZtbnxlVTugfHCU12FtrReEyP1%2Be0CJyCKgFYABjaAIlBARKJQN7aAXgA%2BUD5czpKzYAB0HTgmhuaCCKAqADZnm9AEuEXzaoH%2BgIKIOsYNOJmh%2BFudER93RgBSidG%2FAFAwqgsFLAhEkkVADsyNAgGSiamY2k4yx4yaETQpNKCr6AUqJvhi%2BdjgYLwdsRWLcV9ACVEMoxWLpuPBB0JmWy2FwUlkBEYpWU3DUSFAZVWehq3Hq3CChAEHDyAqKa0a5habV0Q2g2CmW24nQA%2Bs0HHRZVVAABEoAA3kFVqUAL7udOfIIR6MRMjYaS8XirZNp0DSDPZ0C56vrGt59bpn7VgtwKOEdTWDFJ1PpmsAL1rOY%2Bjf6zdAo%2F6DeH2iDYAAMn4aEZTAqiuNhVG6CpAIEEFcHjZ6deK6Z50nqeZ33Cme5UgCCCY9Vmtn9wX7nVm8dtq7xh91fIcZzHUCW36UdPhrSCJy%2FK9akXUAmXwKNMEPYDTwGOsGy%2FKlr0WZZUPQl8BzfMDpzwn9CIIPd0MwkcwPnJsJ1ne103w38F3GXQACEsHwDg4nwbgTS2VI924DR%2FH7UBK3TD9QElCd8zaA0o0YZpYioTDFIbdUkN0ABRIITCsAQyCULQTjOKMkBMc5dnkrCs0%2FL80Wvb8gl%2FaRxgJKNqEwFAUHfOTU1HEDFOKUceW8icYPA9jQA8xDtF0ABhXw6DoAQeC0UUkH4bATCQagjEypQcvkFpN3EM05Eta1bW0ZB0CQFQctTcoqidMxM1AABteqLStVR1AGABdNKwCkOgCnoPheDtA5vCC8RuAAR0wJRSDQUSxBWghNu2uhdtEzQfG4aBmnLTbu2gKNIXgciz3tJIqjbH9Vgbd92xUXy2mwdCdMgcY3VK%2Fwnpjbg42m79KFAWwy0wcU0AQFpLuuvgJnvQgArscsU3ODba1Wc4eRJ9sSZ5c4KnbTxgt8nQwD0dATE6kTGDVSNTgINUwAAGqF85ACKiUABcJTGbu8ETU1p7DVmKYpzjRSV6lV9WlInFWtbpjxrpCuGeQ4SgezQFQUf26B0ZQUAKQuwwsfLXcTaodAVCjFC5dAEnbdeqpyftEmqRQep20D4PQEDv36YNpnPVACrstylogA) | [Lean Template](https://typesig.tardis.ac/aop-2026/api/templates/8/lean)

## Description

*Problem Credits: Izzy Gupta, University of Edinburgh*

In this challenge, you'll be writing logic proofs, but probably not like you've done them before!

In particular, you'll be writing proofs of statements in propositional intuitionistic logic, which is almost like classical propositional logic, except it doesn't allow the law of excluded middle - $p∨¬p$ may not be true for all truth values $p$. This is the same sort of logic that you'd be writing proofs in in Agda, or in Lean if you ignore the existence of `byContradiction` and `em`. However, there's a catch. Instead of writing logic proofs like you would in your theorem prover, you'll instead be proving equivalent statements in a *Heyting algebra*.

A Heyting algebra can be defined from ideas in order theory. We'll view our logic as a partially ordered set, with $≤$ carrying a notion of provability. If $p≤q$, then you can assume $p$ to prove $q$ (sometimes denoted as $p⊢q$).

Additionally, $p∨q$ is defined as the least upper bound of $p$ and $q$, and $p∧q$ is their greatest lower bound.

$⊤$ (true) and $⊥$ (false) are the greatest and least truth values respectively, so $⊤≥p$ and $⊥≤p$ for all truth values $p$.

Finally, implication is defined in terms of the modus ponens deduction rule. In particular, we want $p⇒q$ to satisfy $p∧(p⇒q)≤q$. However, we don't want to permit things like $(p→q)∨r$ to be our implication, that prove more than we want. Thus, we say that $p⇒q$ is the least upper bound of all elements $r$ such that $p∧r≤q.

---

Prove some common identities in propositional intuitionistic logic, namely:

+ $∧$ is commutative.
+ Triple negation elimination holds: $¬¬¬p⊢¬p$.
+ $∧$ distributes over $∨$.

## Hints

1. Note that a lot of the Heyting algebra axioms share a correspondence with introduction and elimination rules from natural deduction. It might be worth figuring out such deductions to inform your decisions on which axioms to use.
2. `below_trans ... imp_app` is a useful pattern. It lets you assume something extra to prove the RHS, and introduces the separate "goal" of then proving what you've just used.
3. For the forward direction of `meet_distrib_join`, I found it useful to use `imp_app` to introduce an assumption of `p` on the right, and prove monotonicity of `⊓` to get rid of the `p` that you additionally get.
    + `meet_mono {p q r : A} (h : p ⊑ q) : (p ⊓ r) ⊑ (q ⊓ r)`

## Proof Strategy

Commutativity proof can be split to cases, with each directly following from `meet` ($⊓$) lattice operation laws.

For triple negation elimination, one might notice that the converse (i.e., $¬p ⊑ ¬¬¬p$, $⊑$ is used in place of $⊢$ for consistency with the code) is much easier to prove. Instead of the converse, one could establish
$$
p ⊑ ¬¬p.
$$
Also, the `meet` operation laws and transitivity of `below` ($⊑$) imply monotonicity of `meet`. By modus ponens (i.e., `imp_curry` in code $((x ⇒ y) ⊓ x) ⊑ y$), one could also derive
$$
¬¬¬p ⊓ ¬¬p ⊑ ⊥.
$$
Combined with $p ⊑ ¬¬p$, by monotonicity, we have
$$
¬¬¬p ⊓ p ⊑ ¬¬¬p ⊓ ¬¬p ⊑ ⊥.
$$
Applying `imp_curry` ($(z ⊓ x) ⊑ y → z ⊑ (x ⇒ y)$) then gives the conclusion.

The distrubitivity of `meet` over `join` ($⊔$) can be also be proved by cases. Necessity ($p ⊓ q ⊔ p ⊓ r ⊑ p ⊓ (q ⊔ r)$) is straightforward:
$$
(p ⊓ q) ⊑ (p ⊓ (q ⊔ r)) ∧ (p ⊓ r) ⊑ (p ⊓ (q ⊔ r)) → p ⊓ q ⊔ p ⊓ r ⊑ p ⊓ (q ⊔ r).
$$
Sufficiency ($p ⊓ (q ⊔ r) ⊑ p ⊓ q ⊔ p ⊓ r$) requires more manipulations. There is no rule to directly handle $p ⊓ (q ⊔ r)$. So we first consider its implication under `imp_curry`
$$
q ⊔ r ⊑ p ⇒ p ⊓ q ⊔ p ⊓ r,
$$
which is much easier to prove. To derive the above expression, notice that
$$
(p ⊓ q) ⊑ (p ⊓ q ⊔ p ⊓ r).
$$
This implies
$$
q ⊑ p ⇒ (p ⊓ q ⊔ p ⊓ r)
$$
Similar condition for $r$ can be derived in the same way. Together, with property of `join` (`x ⊑ z → y ⊑ z → (x ⊔ y) ⊑ z`), they gives the above expression.

Besides, the term $p ⇒ (p ⊓ q ⊔ p ⊓ r)$ also hints towards another intermediate term needed to derive the final conclusion. Notice that
$$
(p ⇒ (p ⊓ q ⊔ p ⊓ r)) ⊓ p ⊑ p ⊓ q ⊔ p ⊓ r
$$
directly follows from modus ponens, and by monotonicity,
$$
p ⊓ (q ⊔ r) ⊑ p ⊓ (p ⇒ p ⊓ q ⊔ p ⊓ r).
$$

## Lean Techniques

It's better to prove monotonicity as an independent theorem since it's reused in later reuse. `lemma` is defined in Mathlib so only `theorem` is used here instead. `rw` in Lean playground rewrites all occurence of the first matched pattern, one could specify `occs` parameter (i.e., `rw (occs := .pos [...])`) for better control (more detail in `rewrite` tactic). Similar syntax could be used to specify selected parameters in theorem pattern matching (e.g., set the intermediate term using `(y := ...)`).

## Solution

See [day8_ternary_circuit.lean](../src/day8_heyting_algebra.lean).
