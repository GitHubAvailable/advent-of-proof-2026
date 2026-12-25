# Day 7: Perfectly Balanced (As All Things Should Be)

Challenge: [Open in Playground](https://live.lean-lang.org/#codez=HYQwtgpgzgDiDGEAEAVCAnU6CeAoXAlsACYCu8ALgQG7JqZIDuAFhhLkkgD5IBySAWgFJASEQBGDtyQAtQcIAMkngAU5SANQTOxDDSIBzJABEI8AsRAAjADYQAogEcANEgBKEGOhcBJYMysEFBDE%2BAD2MBDAqBjA%2BEJIAOIgQVBxwgDKAKoAskgABgCCSICpREgAQnkAXEggxMSBBKFRYKHESADMuDoAZkhQpGBI1fRRgEmE0QzjI0p8LvwAvAB8SKo8vC6yS3xS6ytIW9Iz0i6W%2B8uWM8pzZzJSV7dbqysuqlu8aUgAwgDyvOn5RUABUTlKpIeBNKCRfqpHpgiFDCZjRFIKYxGa7BbLd6cFQvG7KGYAfRchJuh1w8QKvAAmgCkIA8ohB1SgyVI6GSBj6Ay6EF6IGA2ARIxRyNRmHR1zeOw2N34azxByOJxuFxxz22BzuMseWr2jw%2B6QgYH5VHgqQpwhQrCQRCC%2BgwNWRUAo%2FOIUCQ3VC6B5vRGADoKKFfBQhTERcH0TcBFopJtloo1a9lhILUgAGogaykZChPlIayBCi2ASRer8%2FMEZ1IXOIqDVPKAYuAkMRAEa4SAA7R1AI4EeR9SGomYRABlKyHheMI2qANoAXRuCakbUq1TdN2IAaDwBD6g6SAAVP3B26PgU6hhzfEABKZvln9D1gAU%2FUG9X0gRc8BA6BwAEpe7D%2FGsbpTzaB8QCQU5hhiH9QwYAB15FKnmJAnwGR1LA%2FeFwMsH8PgAMVIaxrBqO8%2B26QjrBAlDsLBWDgBgqD4MQ%2BZJFsEMn0AQIIPw4hjkMA4C6nQ1iIHYqBACCCD8xN4pB%2BKoqAOLBSQnwkmoBTBBT4Ckj5XAIGAYGLT9v0FWodHQABuCsKCLCASxIAh%2BT7Ey6JFEcq3HJBXLHMNxk8xEZngFxZ0CuctineAZ38lxwOXGooGCm4H3IoiqPA2R4B%2FP0xCGaonMSiiUtudK%2FQAJlipBZ0i8qZ2VGLLHdLY8uSwTZFOIqspi3Kkso5qILBDLStnCDUjVALHQ6uLetq%2Brlka7q2hotrspI0CuoK1r%2BrKuqPnAndTmQ58NF3A9DJwXAKFYL0jRkm8QMJcFv1MdiaMY%2BihkkTgQA3YNDssL6t32FDZME7CMrEP7tyOwGbuBiD%2BvBoZkMsPBOE%2FSF3XAgAeMzllR6Beqx5YdDMHRtp%2Bw74ABg6d3afcwS%2FU7zogS7BlWuo7q9dBHuo3qKZehj3pqeHdqFsF4ZYzgJZQ1n5p50GRZpg9ZrWvqSvhpCIORum0cdAmtbx05ddx90Kd1onzHYD5Pghc30CQRmwQIdB4FIQJ3UsF3rBDbp0FCQZ7f0ZJoHwIgyEoGhkE%2BR3ncCJhWE5mZAFYNwAlXakBPAGVdmYDofAAPJBBWqSOnZdihcJG%2BEc7zhFC%2BjkuZn5QUK%2Fzr4o%2BL3C%2B2r4u%2FQgAdiIfUh%2Bzohjm6LmOxViNU%2FWTm5SBmSe05uahZ4O3PBS2EYv2wP0s%2Bzrue6QfvqBgh9N%2B7wcD9LqQ%2FXBYB3RXm515wK%2Fy530%2FiPPlCT738%2FZ%2FrpA77XmIG8%2FS%2FxzrvM%2B%2FYj6f3AYfS2LdXZ238CGJo1hBSkEhPka%2BUA8iqTaHkeu%2F5eTDxrn6dIAw8Kc2QAXOBIZxjKB9jAWeU8eBz3vugbMS80KklJFsPCmZISz0wX%2FSuzDf7%2F2WDvUhYByEQGQIAciI84kLIRQy2gFbDAHtBeDIzBQiMAQckBByB0C6X0sgE6xk7w2mNhzR6Z0Lqc0GCZdmD1KAoV5oiI%2B2d3TYHdNUXyIx%2BaSz3mBQSFNPF5ygDBZC8ARZ7zCTuPe3iEYaz6BzPAqZ0jaN0edfReRnzYMrEgYAoQQzuwINYCwNhkCMECMwVSgpwRgEsEQDkTRqy9DwQKbBroMEQl7IzZmXIwCEiKRQQkpTylWFsG9SWAAapAgBgIlolQkeFAPyKKkRQpA8iHyAAAife%2FY1mv32dQSmaF37qyRikoy%2BBSyIg3rgIAA) | [Lean Template](https://typesig.tardis.ac/aop-2026/api/templates/7/lean)

## Description

*Problem Credits: Kanish H R, University of Edinburgh*

In this challenge, you will prove some properties regarding a balanced ternary system.

Most circuits in the modern world use the binary representation (1/0) to represent data. Unlike binary for a boolean circuit, we use a balanced ternary representation, using the digits $-1$, $0$, $1$, represented as `N`, `Z`, and `P` respectively.

A number is a list of digits with the least significant digit first.

The function `val` gives the integer it stands for. For example:
```
val [N, N, P] = -1 + 3 * (-1) + 9 * 1 = 5
```

As defined [in this blog post](https://louis-dr.github.io/ternalu3.html), the adder is built up in stages, similar to a binary adder:

+ Three **gates** combine two digits: `sum` (addition modulo 3), `cons` (consensus) and `any` (saturating sum). In Agda, these are `⊕`, `⊠` and `⊞`.
+ A **half adder** adds two digits, producing a `sum` digit and a `carry`.
+ A **full adder** adds three digits, using two half adders.
+ The **ripple-carry adder** `add` takes a carry digit and two numbers. It applies a full adder at each position, passing the carry on to the next. The numbers may have different lengths, and missing digits count as `Z`.

The gates are defined as follows:
```
-- SUM `A ⊕ B`: addition mod 3
def sum : Tern → Tern → Tern
  | N, N => P | N, Z => N | N, P => Z
  | Z, b => b
  | P, N => Z | P, Z => P | P, P => N

-- CONS `A ⊠ B`: consensus
def cons : Tern → Tern → Tern
  | N, N => N
  | P, P => P
  | _, _ => Z

-- ANY `A ⊞ B`: saturating sum
def any : Tern → Tern → Tern
  | N, N => N | N, Z => N | N, P => Z
  | Z, b => b
  | P, N => Z | P, Z => P | P, P => P
```
The correctness of the half and full adders is provided.

A set of gates is functionally complete if every boolean function can be built by composing them. In binary, {$∧$, $∨$, $¬$}, {NAND} and {NOR} are all functionally complete.

Our three ternary gates are not functionally complete: for example, since there are no constant inputs, no circuit can output `P` when both of its inputs are `Z`. But we can ask a more relevant question. Does the adder really need all three gates? In particular, could `sum` be built out of `cons` and `any`?

To make this precise, we define circuits:

+ A `Circuit` is built from the two inputs `𝕒` and `𝕓` by applying the gates `sum`, `cons` and `any`. (There are no constant inputs.)
+ `eval u v c` is the output of `c` with inputs `𝕒 = u` and `𝕓 = v`.
+ A circuit is `SumFree` (`sum-free` in Agda) if it uses only `cons` and `any`.

---

For the first part, prove that `add` is correct: for every carry `c` and all numbers `xs` and `ys`,
```
val (add c xs ys) = c + val xs + val ys
```
where `c` is the integer value of the carry digit.

For the second part, prove that sum cannot be implemented as a composition of `any` and `cons` gates. That is, prove that there is no `SumFree` circuit `c` with `eval u v c = sum u v` for all `u`, `v`.

## Hints

1. How is a ripple carry adder defined? You may find it beneficial to look at what `add` does at a single position. You may need to generalise this for any carry `c`.
2. In binary, we know that $∧$ and $∨$ can never build $¬$. Look for the property that every circuit made out of `cons` and `any` has, but `sum` does not.
3. You may find it beneficial to show that `any` and `cons` are monotone. Every `SumFree` circuit is monotone in both inputs (if `u.toInt ≤ u'.toInt` and `v.toInt ≤ v'.toInt`, then `(c.eval u v).toInt ≤ (c.eval u' v').toInt`). However, `sum` is not monotone.

## Proof Strategy

`add_correct` follows from the definition of `val` and `add` and the existing correctness theorems. The proofs requires generalized induction over both `xs` and `ys` to unfold `val` and `add` to each case.

For `sum_not_buildable`, one could use proof by contradiction. Negate the conclusion and select a pair of ternary states whose result for `sum` is different from both `cons` and `any`. Still, this requires induction on `Circuit` constructor. Simplify with existing `Circuit` functions and other operator definitions to close each case.

## Lean Techniques

Use `generalizing` to specify the arguments in the produced induction hypothesis. `replace` could directly update a hypothesis with a new proof so that one don't need to keep the old one if no longer useful.

## Solution

See [day7_ternary_circuit.lean](../src/day7_ternary_circuit.lean).
