# Day 1: Encryption

Challenge: [Open in Playground](https://live.lean-lang.org/#codez=LTAEFEDsGMCcE8AOAXUBDUBbApgZ12gObZagDuAlsgBbqgDW28DAdAFAAm2AZqNjKADekUAC5QAOTTIAvqAAU9UuIBCVAGrZooSAEoxoNck3aRogLwNQAPVtY2bEKAAiWhClA0S0ComrZYZGwAD1RtShpQKlwGJlZOHlAubWEDKVkFJW1VDS0dfRzjPLNLJVtrUGgHJwxy0AAjGztGyzQ2LwB7WGxMUGCugH1oNBhsABshM0lpOXkMRsKTfINa5qaKlroLBvg2UFBYMlAAbSMTFn7YAbR8DugAGkNc6AvB3HHuR7OtV6uALwCHQAutUwABhahoMZjfjEXCglxuJDICiQQjoET8ODI7AcLB4AjEA5aDoANwCMS8oC6FEIqKh%2BPwRGw7E63V6HWQiCGXW60FQqXE6VmSl6i2KBSSeSU8ixVkw%2BksYss9V2%2B1wvN2jjAACVsABXXCo9EYRjMGFoegxVHcLqYaQUDoiMAADQA8jrjZVfP5AiFkDFuuSoZT%2FKB3TrqbwvBRYKBEGM0KigqFcKz%2FF0etSuQNuobcQMzZM0jNMlgBgBGcsAJgM31MBT2%2Bz4AlFlfWLe0bdrSvbdUwA1r21VTY1sAQCPAwTQ%2FLGzCdJCL9sQMQwOCZRN6yA6UQD3r8ARTYXYTm0QewIZ0nOoXrQ9Q6%2BtQvTAiAC3C0qHecC08AAhO0M3ZbNuVfWB335AYvz5ZhBWmDJ5F6bIniKBsDCbfZAGAiBhHjlUVQEsbRAHIiUBAAAiBgAHIcNbcjSAI0BACTCCj8KsYc1VAMcJyAA) | [Download Template](https://typesig.tardis.ac/aop-2026/api/templates/1/lean)

## Description

*Problem Credits: Selin Basaran, University of Edinburgh*

In this challenge, you will prove some properties of an encryption scheme.

The one-time pad encrypts an `n` n-bit secret message `m` by XORing each of its bits with the corresponding bit of an `n` n-bit secret key `k`, giving the ciphertext `c`. Decrypting is the very same operation: XOR the ciphertext with the key.

Used correctly, the one-time pad is perfectly secret. For any message there is exactly one key that produces a given ciphertext, so an attacker who sees the ciphertext `c` can't figure out the message: every message has a key that explains (decrypts) `c`.

Used carelessly, it falls apart. If the same key encrypts two messages, XORing the two ciphertexts cancels the key and reveals the XOR of the messages.

---

Prove all three theorems in the template:

1. Correctness: decrypting an encrypted message with the same key recovers the original message.
2. Key reuse leaks: XORing two ciphertexts made with the same key `k` gives the XOR of their two messages.
3. Perfect secrecy: for any message `m` and ciphertext `c`, there exists a key `k` with `k ^^^ m = c`, and every key `k'` with `k' ^^^ m = c` is equal to `k`.

Existence needs you to construct the key, and uniqueness needs you to show no other key can work. All three come down to XOR cancelling itself.

## Hints

1. For the first two theorems, unfold `enc` and `dec` so that only `^^^` is left. Then rearrange with `BitVec.xor_assoc` and `BitVec.xor_comm` until two copies of `k` sit next to each other, and use `BitVec.xor_self` and `BitVec.zero_xor` to make them vanish.
2. For perfect secrecy, solve `k ^^^ m = c` for `k` as you would solve `k + m = c`. Instead of subtracting `m`, XOR with `m`. <br />
XORing with the same value twice gets you back where you started (`a ^^^ b ^^^ b = a`). This is given to you as `xor_cancel`.
3. Take the key to be `c ^^^ m`. Existence is then exactly `xor_cancel`.
For uniqueness, assume `k' ^^^ m = c`. Rewrite `k'` as `k' ^^^ m ^^^ m` (using `xor_cancel` backwards), and then replace `k' ^^^ m` with `c` using the hypothesis.

## Lean Techniques

The definitions of `enc` and `dec` functions are simple. Unfold them, and simplify using existing lemmas and some built-in `BitVec` lemmas about XOR are enough.

## Solution

See [day1_xor.lean](../src/day1_xor.lean).
