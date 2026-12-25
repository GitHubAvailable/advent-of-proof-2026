# Day 11: Trust the Process

Challenge: [Open in Playground](https://live.lean-lang.org/#codez=JYOwJgrgxgLsBuBTABAQVsA9iAzsgFALLIBcyAKgJ4AOiAlMgO4AWiATogFAA%2Byo1BALalkhOj2SYIMISLGdO8AIZtgSgEYAbFAG9iZKrQC%2BCsIgBmyHDEwD8MsgBlg1gujjY8YhmQAKbW1IAXmQZEIBtAF1TCz4QO185ZEAkwmRnV3x3LFxRBlT%2FWwZ7EXSZTIxPXJ9kAoESELDkKORACiJkQGAiZGEYAHIAGhqu0J7kQHIiUOQQrM8AOn4hkjJemMspMuEyMQJEpxcy6Zyt%2FIDqIoc0vbcKw7pq2uCJiMjWjuGBxN6xx7RrnBm1hZLHoKUCQDBIOIwdjaJRIPBkfClK4eG55AhI8oory3FIXDIHbG4%2B4sdhcXggYCaESgKFsGFwprPZpRCRQTwAfW05jKVOEICKzGpIFp9MQeF5yH5BCUIgJuSFIsQsLF0tIZE0DGE%2BBli0l4l4bNw7NUAHNmDyhlL8IKyDToUqGRKrTqflj5bbhfbleLVbrBEUdWR%2BStkNQVNtkABFEqXTHZQnHQoEc4YuXeET3eqvGCAQIJQoAggneoTz42jMHzXztdIdKtzBdCIPA0DgEJcAGFNJgcIgwDH8b95YmBCSOBIKVTbTgO12e4zWZhBFqZP6CDa%2BFPO93ezBqu3N7P8P9pIDkHN4iedyGoPuI7t%2B26jjUTmc%2B%2FsB%2Bm%2FCcHh9KxuZ9uFBgVhMA4YQoGYJRNG0EATRQfBBBwE05BfO83wfHESE4ZBsOQa8ZwIMM2AIeZ8HMCAQGQdlkEAMsIrBsU4igBBCkOsQoGBkQAUwm%2BZo2kacIj2XRCBjPARmOeLN1EoLCrBAtgpKAA) | [Lean Template](https://typesig.tardis.ac/aop-2026/api/templates/11/lean)

## Description

*Problem Credits: Ari Iustus, University of Edinburgh*

In this problem, we're going to look at a simple model of *concurrency* - different processes sending and receiving data over a shared network. We're going to model these processes using "traces" - lists of network actions. A process is represented by the collection of all possible traces in all possible network environments (that is, all possible inputs and outputs from *other* processes).

Fix a collection of messages $M$. An *action* is either an input $\texttt{inp m}$ or output $\texttt{out m}$, where $\texttt{m}∈M$. A *trace* is a list of actions. A *process* is a set of traces.

We define the following basic processes:

+ The null process $stop:=\{[]\}$.
+ For a family of processes $P_m$, the input combinator $\texttt{inp} P_m :=\{[]\} ∪ ⋃_{m∈M} \{\texttt{inp m}::t∣t∈P_m​\}.$
+ For a process $P$, the output combinator $\texttt{out} P:=\{[]\}∪{\texttt{out m}::t∣t∈P}.$ Note that we include the empty list. This is because we allow our processes to halt or "get stuck" any time they make a network operation.

For processes $P$ and $Q$, their parallel composition $\texttt{par} P Q$ is the set of traces interleaving a trace of $P$ and a trace of $Q$. A list $l$ interleaves lists $m$ and $n$ if $l$ decomposes into $m$ and $n$ as ordered sublists. For instance, $[1,4,2,5,6,3]$ interleaves $[1,2,3]$ and $[4,5,6]$.

Most of the traces we associate to a process are nonsense on their own, because they require a specific sequence of external inputs and outputs. However, these "open" traces are necessary to define parallel composition. We make sense of the traces of a process as follows.

A trace is *closed* if every occurrence of *out m* is immediately followed by *inp m*. The *closure* of a process is the subset of closed traces - this represents the possible executions of a process on a closed network.

As a note for Agda users, the `case_of_` function is given to you to make it easier to perform case splits.

---

Consider two processes running in parallel: one that outputs $\texttt{msg}$, and one that takes an input and immediately stops. Prove that the only closed traces are the obvious ones: `[]` and $[\texttt{out msg},\texttt{inp msg}]$.

## Hints

1. There's a lot of possible cases - work through the problem systematically, unfolding one combinator at a time. It might be easier to characterise the intermediate traces first.
2. Use cases and congr to simplify list and constructor equalities in assumptions and the conclusion, respectively.
3. Consider the shape of t that you get from close. In the case that t is not empty, prove the following from the hypotheses about the two components:
    + Either the input trace is empty or it only contains the input of some message m'.
        - `h₁ : t₁ = [] ∨ ∃ m', t₁ = [.inp m']`
    + Either the output trace is empty or it only contains the output of mess.
        - `h₂ : t₂ = [] ∨ t₂ = [.out msg]` Use `have` to state these as intermediate lemmas. Then, continue by using `cases` on the `interleaves` inductive predicate, and use the above hypotheses to rule out impossible cases (for example with `cases h`, which closes goals where constructors don't match).

## Proof Strategy

Every function defined here has only one case. So we can first simplify them all. This leaves a few instance `interleaves` and `isClosed` predicate. The trivial case (i.e., `t = []`) is easy for both direction. For the general case, sufficiency can be proved by dividing to cases for each predicate of `interleaves`. Most of them will run into contradictions and the only valid case gives the goal. For necessity, rewrite goals and supply instances based on the definition of `t`. Then apply `interleave` and `isClosed` constructors to reduce them to their base cases.

## Solution

See [day11_concurrency_model.lean](../src/day11_concurrency_model.lean).
