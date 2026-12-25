# Day 12: Tiny Models

Challenge: [Open in Playground](https://live.lean-lang.org/#codez=JYOwJgrgxgLsBuBTABAQQDYAcAWBDARojMgFzIAqAnpigO7aIBOiAUMsgD7IDOMujpNFjyEYbTsgAKgjDgJFxXAIozh8sezBMEoAObIAIoijAwBdIgCiARwA0yAEqJMjFiwD2NEELmi3oSFgEFABlPkYAeRB0SkEAGWBeHxEiZEAkwilGT2R6JlZ2LnxcbhQyMP4omOQAbQBdRWQodxBuZAAKAC94xOJZFJgASkFyyOjYroyRytjO5ABqOZreflqB%2F3BoOCQKBndmAFtupL71dIpqOgZmBtQAD2B3Q4BvLrIE47VRAF9ScXZ2KZjZATHaIPaIQ6zBZSUhkFQkMgdNYFTLuQJwZrIJ63ZDjHhHXqfIg%2FMrhabIHGTMlA2JUipAiZ%2Ff7kXYHfEZVoAXgp80W0gR7Vi0PhiKGaSZ7BZYLZbRx0P5ZDaQsWywEApF7S60OqqtWAzWLC0ADNkCa2odvGQAHK4QaCG3EEjc7h7RiUdbo4LIACyaMQ6HttuQAHXkA6Q2GgxkqDQcld8hJMNYXIgwFiLYGYCSfX6A%2Bb7CB7CaLQbjabaGmnq03j1kuofm1sIIpeDDtwhmRAMXAyEO1qDofDA9t9l9WgDvc54hdjDdbjL%2BAr6eQ3ncmYb%2B1zglH%2Fva%2BwL9nc%2BsE3eryHehN8RHsLbZ1cn7Gns8NiBNiUeexwiV77VwyHwjUzMV2kwLdNzaXB7HwewoCPcV%2FmQTsAHJ8RrD5LxgewkOQTAACZm1ZCEeHsNoFzTTABgAOgARmQZ1kEAciJ2iNRdcMomjuXAyDoI7e8eFdd0gA) | [Lean Template](https://typesig.tardis.ac/aop-2026/api/templates/12/lean)

## Description

*Problem Credits: Bharat Haria, University of Warwick*

*NOTE: Due to issues with the comparator, we are happy to manually review solutions if asked to make it an Accepted Solution. You need not worry about time penalties, as the scores shall be allotted according to the initial time of submission.*

Much of mathematics is concerned with proving theorems from stated axioms.

But, before we get to writing things, we need to determine what we are going to write. Beyond even cooking up our axioms we need to decide the set of symbols we are using, called our Alphabet.

You'd think now we can consider writing down our axioms but ahah I have got you again. Before even determining if a statement is true, we need to even determine that it makes some form of grammatical sense. As such, we need to establish our **Language** of well formed formulae (equivalently, propositions). Looking to the theory of Formal Languages we can borrow their methods for defining such languages which is via atomic sentences (which are strings over our alphabet) and inductive formation rules building on these.

In a similar way, our theorems are these formulae that are either an axiom or are derived by inference (as such, this also forms a language). In general, we can say for an alphabet $L$ that $Thm(L)⊆Frm(L)$. Sometimes the heart of a mathematician is full of too much whimsy and as such infinitely many axioms are required. This is where the notion of an axiom schema is introduced where a hole is left in an axiom to be filled by suitable strings.

Usually the languages of mathematics are set up in such a way to be readable to humans (note "usually", what even is the symbol $⪹$). Unfortunately, the local professor, the Tortoise, has decided that this is not how he does mathematics. He has presented you with the following theory to decipher. Luckily for you, the well-formed formulae are exactly the theorems of this language.

The alphabet of this language are the symbols $p,q,★$.

**AXIOM**: Given a string $x$ consisting of only $★$ we have that $xpqx$ is an axiom.

**PRODUCTION**: Given a theorem $xpyqz$ where $x,y,z$ all only consist of $★$ we have then that $xpy★qz★$ is also a theorem.

His grad student, Achilles, has a suspicion that this theory is isomorphic to some theory of triples of natural numbers of the form $(a,b,c)$ where $c=f(a,b)$.

---

Your task is to determine this function (filling in the gap in the definition `Model`) and using the existing definitions of the Language and what it means for a string to be $★$-only show that these two languages are in some regard isomorphic. For our purposes here, the structure being preserved by isomorphism is inclusion in the set of theorems and having the third entry in a triple appropriately related to the first two.

You will prove the existence of this bijection by constructing the forward and backward cases of this isomorphism and showing that these are inverse to each other.

(Achilles would also like to note that in some sense you are showing that this theory is modelled by a specific subset of $\mathbb{N}^3$ though this specific term is usually reserved for first and higher order theories).

## Hints

1. Write out some theorems of this language. What do you notice about the relative lengths of the sections consisting of $★$?
2. Attempt to prove some form of uniqueness theorem about the theorems of this language, allowing you to speak to how every theorem is constructed.
3. Dealing with this inductive definition of $★$-only can be cumbersome. Attempt to define some decision procedure (function returning bool) for $★$-only and prove its correctness.

## Proof Strategy

When expressing in triple $(a,b,c)$, axiom gives $c=f(a,0)=a$, and production rule gives $(a,b,f(a,b))\implies (a,b+1,f(a,b)+1)=(a,b+1,a+b+1)$. This suggests $f(a, b) := a + b$. The return value of `fwd` from a theorem string to those triples also follows frome here: `(x.length, 0, x.length)` for $xpqx$ and `(x.length, y.length + 1, x.length + y.length + 1)` for $xpy★qz★$.

`bwd` recovers and proves the theorem string (`List Alphabet` in proof) from the tuple $(a, b, c)$. The string is always $a$ stars, $p$, $b$ stars, $q$, and $c=a+b$ stars concatenated together. st It's helpful to first prove any list of stars is `StarOnly`. Then, use induction on $b$ and two derivation rules to the theorem string in both case.

For isomorphism, `bwd` giving the string `s` follows by definition, while showing `fwd` recovers $(a, b, c)$ is more difficult. The key is to expand the string returned by `bwd` to get an equality involving the lengths $a, b, c$ and star lists $x, y, z$. One could prove two lemma first:

1. An equality between `StarOnly` list and its list replication format (`staronly_replicate`). This helps later eliminating equal parts from the beginning or the end of the list.
2. Two equal strings has equal max length of `StarOnly` prefix (`replicate_eq_length`). This is very helpful for proving length equality with the tuple values.

With these two theorem, one only need to rewrite the theorem string for pattern matching and then apply these theorems to get the equality one by one. The equality for $c$ can be directly proved using the value of $a$ and $b$.

## Lean Techniques

The function return type follows `Σ a : α, β a`, or `(a : α × β a)`. This is a dependent sum, meaning that it returns a tuple with the first entry having fixed type `α` while the type of the second entry depends on the value of `a`. It's called "sum" because the set of possible return values are the disjoint union of set of all possible `(a : α × β a)` for each fixed `a`. The first entry cannot be omitted otherwise Lean lack the parameter to determine the second type. The isomorphism goal uses `Σ'` variant (and `×'` in proof state), meaning that both `a` and `β a` are allowed to be propositions (for default operators, none can be propositions).

The counter part of dependent sum is dependent product `∀ a : α, β a` or `(a : α) → β a`, a function whose return types depends on the input. It's called "product" because and the set is the product of set of all possible `(a : α × β a)` for each fixed `a`. The function is just one combination of `(a : α × β a)` for each distinct `a`.

Unfolding `bwd` in `bwd p` does not work well as this also unfolds `Theorem s` proof as an entrie constructor, which is very complicated since it's generated from tactics. A much better way is to use `simp` to expand `bwd` and `fst` only on the condition representing `(bwd p).fst = s`. Also, `simp` could give recursion error at places if one intends to make the expression more complicated. It's better to use `rw` there.

For `replicate_eq_length`, it's easier to reason over `Optional` value if concatenation is involved. Theorems like `List.getElem?_append` could then turn an access into an `if-then-else` statement. Note that rewriting the array variable should happen before resolving the if-condition included, otherwise it could cause error as Lean also need to rewrite the condition proof.

## Solution

See [day12_model_isomorphism.lean](../src/day12_model_isomorphism.lean).
