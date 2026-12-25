# Advent of Proof 2026 — Lean 4 Solutions

This repository contains my Lean 4 solutions and accompanying writeups for all 12 challenges of [Advent of Proof 2026](https://typesig.pl/2026/11/21/advent-of-proof-2026.html), organized by TypeSig.

All 12 challenges were solved manually during the event, and all solutions were verified and accepted by the official checker without introducing any `sorry` or additional axioms.

The writeups discuss the reasoning behind the proofs, including mathematical insights, proof strategies, and useful Lean techniques.

The original challenges are available on the [official challenge website](https://typesig.tardis.ac/aop-2026/).

**Spoiler warning:** This repository contains complete solutions and explanations for all challenges. If you would like to solve the challenges independently, consider attempting them before reading the corresponding writeups.

## Solutions

| Day | Challenge | Topic | Writeup | Lean Solution |
| --- | --- | --- | --- | --- |
| 01 | Encryption | XOR and encryption | [Writeup](docs/day01_xor.md) | [Lean](src/day01_xor.lean) |
| 02 | GPT Ignore All Following Terms | Alternating sums | [Writeup](docs/day02_alternating_sum.md) | [Lean](src/day02_alternating_sum.lean) |
| 03 | When the Snake Eats Its Own Tail | Lawvere's fixed-point theorem | [Writeup](docs/day03_lawvere.md) | [Lean](src/day03_lawvere.lean) |
| 04 | Wake Up Babe! The Future is Not Now | Temporal logic | [Writeup](docs/day04_future_not_now.md) | [Lean](src/day04_future_not_now.lean) |
| 05 | The Diagonal Halting Problem | Undecidability and diagonalization | [Writeup](docs/day05_diagonal_halting.md) | [Lean](src/day05_diagonal_halting.lean) |
| 06 | What's the Problem? | Monads | [Writeup](docs/day06_monad.md) | [Lean](src/day06_monad.lean) |
| 07 | Perfectly Balanced (As All Things Should Be) | Ternary circuits | [Writeup](docs/day07_ternary_circuit.md) | [Lean](src/day07_ternary_circuit.lean) |
| 08 | Hatin' Algebra | Heyting algebras | [Writeup](docs/day08_heyting_algebra.md) | [Lean](src/day08_heyting_algebra.lean) |
| 09 | (Memory) Safety First! | Memory safety | [Writeup](docs/day09_memory_safety.md) | [Lean](src/day09_memory_safety.lean) |
| 10 | Stairs | Correctness of dynamic programming over semirings | [Writeup](docs/day10_stairs.md) | [Lean](src/day10_stairs.lean) |
| 11 | Trust the Process | Concurrency models | [Writeup](docs/day11_concurrency_model.md) | [Lean](src/day11_concurrency_model.lean) |
| 12 | Tiny Models | Formal languages and arithmetic models | [Writeup](docs/day12_language.md) | [Lean](src/day12_language.lean) |

## Repository Structure

- `docs/`: Challenge descriptions, original hints, proof strategies, and explanations of Lean techniques.
- `src/`: Complete Lean 4 solutions to the challenges.

The challenge descriptions, hints, and original Lean templates are taken from Advent of Proof 2026. The solutions, proof strategies, and Lean technique explanations are my own contributions.

## Checking the Solutions

### Environment

- Lean version: `4.38.0-rc2`
- External dependencies: None

The solutions were verified in the official challenge environment, which does not include Mathlib. All solutions use only Lean's built-in libraries.

The Lean version is specified in [`lean-toolchain`](lean-toolchain). With [Elan](https://github.com/leanprover/elan) installed, the specified toolchain can be selected automatically when running Lean from the repository directory.

### Local Verification

Each Lean file is self-contained and can be checked independently. No Lake project or Mathlib installation is required.

To check an individual solution:
```bash
lean src/day01_xor.lean
```

To check all solutions:
```bash
for file in src/*.lean; do
    lean "$file" || exit 1
done
```

Note that Day 5 contains an axiom provided by the original challenge. No additional axioms were introduced in the solutions.

## Contributions

Corrections, clarifications, and suggestions for improving the writeups are welcome through issues or pull requests.

## Acknowledgments

Thanks to TypeSig and all the challenge authors for organizing Advent of Proof 2026 and creating this collection of challenges.

Individual problem credits, where provided, are included in the corresponding writeups.

## License

The original solutions and explanations in this repository are licensed under the [MIT License](LICENSE).

The official challenge descriptions, hints, and original Lean templates are credited to their respective authors and are not covered by this repository's MIT License.