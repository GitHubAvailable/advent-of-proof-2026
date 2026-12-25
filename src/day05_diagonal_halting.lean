inductive Comp (α : Type) where
  | halt : α → Comp α
  | loop : Comp α

-- A computation `c` is "defined and equal to" `x` when it halts with the value `x`
abbrev DefEq {α : Type} (c : Comp α) (x : α) : Prop := c = Comp.halt x

-- A computation is "defined" when it is defined and equal to some `x`
abbrev Defined (m : Comp Nat) : Prop := ∃ x : Nat, DefEq m x

-- A computation is "undefined" when it is not defined and equal to any `x`
abbrev Undefined (m : Comp Nat) : Prop := ∀ x : Nat, ¬ DefEq m x

-- We assume an evaluation function
axiom eval : Nat → Nat → Comp Nat

inductive Dom : Nat → Nat → Prop where
  | accept {x e : Nat} : Defined (eval e x) → Dom e x

abbrev Enumerates (e : Nat) (A : Nat → Prop) : Prop :=
  ∀ n : Nat, Dom e n ↔ A n

abbrev Halts (e : Nat) : Prop := Defined (eval e e)

abbrev Loops (e : Nat) : Prop := Undefined (eval e e)


-- ********* CHALLENGE BEGINS *********

-- 1. Show that a function cannot both halt and loop
theorem halt_and_loop_false (e : Nat) : Halts e → Loops e → False := by
  intro h₁ h₂
  unfold Halts Defined at h₁
  unfold Loops Undefined at h₂
  obtain ⟨x, h₁⟩ := h₁
  specialize h₂ x
  contradiction

-- 2. Show that all functions either halt or loop
theorem halt_or_loop (e : Nat) : Halts e ∨ Loops e := by
  unfold Halts Loops Defined Undefined
  by_cases h : ∃ x, DefEq (eval e e) x  -- `grind` directly proves it, but only counts at 10%
  . left
    exact h
  . right
    intro x h'
    exact h ⟨x, h'⟩

-- 3. Show that there is no `e` that enumerates `Loops`
theorem turing (e : Nat) : ¬ Enumerates e Loops := by
  unfold Enumerates
  intro h
  specialize h e  -- connect to `Halts` and `Loops`
  by_cases Dom e e
  . rename_i h_dom  -- `Dom e e` implies halt
    have h_loop : Loops e := h.mp h_dom
    cases h_dom
    rename_i h_halt
    rw [← Halts] at h_halt
    exact halt_and_loop_false e h_halt h_loop
  . rename_i h_neg_dom  -- `¬Dom e e` implies `¬Loops e`, which implies `Dom e e`
    have h_mpr_contra : ¬Dom e e → ¬Loops e := by
      intro h₁ h₂
      rw [← h] at h₂
      contradiction
    have h_defined : ¬Loops e := h_mpr_contra h_neg_dom
    simp [Loops, Undefined] at h_defined
    rw [← Defined] at h_defined
    have h_dom : Dom e e := Dom.accept h_defined
    contradiction

-- ********* CHALLENGE ENDS ********* --


-- Extra material: finishing the connection to the undecidability of halting

-- Defining complement explicitly (with prime to distinguish from the Prelude)

abbrev Complement' (P : Nat → Prop) : Nat → Prop := fun n => ¬ P n

-- Showing that `Loops` is the complement of `Halts`
theorem not_halt_loop {e : Nat} : Complement' Halts e → Loops e :=
  fun h x hx => h ⟨x, hx⟩

theorem loop_not_halt {e : Nat} : Loops e → Complement' Halts e :=
  fun hl h => halt_and_loop_false e h hl

theorem loop_iff_not_halt {e : Nat} : Complement' Halts e ↔ Loops e :=
  ⟨not_halt_loop, loop_not_halt⟩

-- A theorem in computability theory says that a predicate and its complement are c.e.
-- exactly when the predicate is decidable. Since our coding here is opaque, we can take
-- the statement as a definition of "decidable":
def Decidable' (P : Nat → Prop) : Prop :=
  (∃ e, Enumerates e P) ∧ (∃ e, Enumerates e (Complement' P))

-- Concluding that the halting problem is not decidable, using that `Loops` is not c.e.
theorem turing_full : ¬ Decidable' Halts := by
  intro ⟨_, e, Hen⟩
  exact turing e (fun n => (Hen n).trans loop_iff_not_halt)
