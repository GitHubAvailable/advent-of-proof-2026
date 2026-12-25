inductive Actions (M : Type) where
| inp (m : M)
| out (m : M)

variable {M : Type}

def stop (t : List (Actions M)) : Prop := t = []

def inp (P : M → List (Actions M) → Prop) (t : List (Actions M)) : Prop := t = [] ∨ ∃ m t', P m t' ∧ t = Actions.inp m :: t'

def out (m : M) (P : List (Actions M) → Prop) (t : List (Actions M)) : Prop := t = [] ∨ ∃ t', P t' ∧ t = Actions.out m :: t'

inductive interleaves : (List (Actions M)) → (List (Actions M)) → List (Actions M) → Prop where
| nil : interleaves [] [] []
| cons_left (l m n) (h : interleaves l m n) (a : Actions M) : interleaves (a :: l) m (a :: n)
| cons_right (l m n) (h : interleaves l m n) (a : Actions M) : interleaves l (a :: m) (a :: n)

def par (P Q : List (Actions M) → Prop) (t : List (Actions M)) : Prop := ∃ t₁ t₂, P t₁ ∧ Q t₂ ∧ interleaves t₁ t₂ t

inductive isClosed : List (Actions M) → Prop where
| nil : isClosed []
| comm (t m) (h : isClosed t) : isClosed (.out m :: .inp m :: t)

def close (P : List (Actions M) → Prop) (t : List (Actions M)) : Prop := P t ∧ isClosed t

theorem challenge (msg : M) (t : List (Actions M)) :
    close (par (inp (fun _ ↦ stop)) (out msg stop)) t ↔ t = [] ∨ t = [.out msg, .inp msg] := by
  simp [close, par, inp, out, stop]
  constructor
  . intro h
    cases t with
    | nil =>
      left
      rfl
    | cons m t' =>
      right
      obtain ⟨h_par, h_close⟩ := h
      cases h_close
      rename_i t' m ht'
      simp

      -- Decompose `h_par` to different cases
      cases h_par <;> rename_i h₁
      . cases h₁  -- contradiction
          <;> rename_i h₁
          <;> cases h₁
        rename_i h₁
        cases h₁
      . obtain ⟨a, h₁⟩ := h₁
        obtain ⟨h₁, h₂⟩ := h₁
        obtain ⟨_, hm⟩ := h₁
        rcases h₂
          <;> rename_i h₂
          <;> rcases h₂
          <;> rename_i h₂
          <;> rcases h₂
          <;> rename_i h₂
          <;> simp at hm  -- get `msg` equality
        simp
        obtain ⟨_, hl⟩ := hm
        cases h₂ <;> simp [*] at *  -- eliminate case and get `t'` equality

  . intro ht
    constructor
      <;> cases ht
      <;> rename_i ht

    -- Prove `par`
    . left
      left
      simp [ht, interleaves.nil]
    . right
      exists [Actions.inp msg]
      constructor
      . exists msg
      . right
        simp [ht]
        apply interleaves.cons_right
        apply interleaves.cons_left
        apply interleaves.nil

    -- Prove `isClose`
    . simp [ht, isClosed.nil]
    . simp [ht]
      apply isClosed.comm
      apply isClosed.nil
