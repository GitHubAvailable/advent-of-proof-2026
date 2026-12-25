inductive Alphabet : Type where
  | star : Alphabet
  | P : Alphabet
  | Q : Alphabet
  deriving DecidableEq, Repr

open Alphabet

inductive StarOnly : List Alphabet → Prop where
  | base : StarOnly []
  | cons (z : List Alphabet) : StarOnly z → StarOnly (z ++ [star])

inductive Theorem : List Alphabet → Type where
  | Axiom {z : List Alphabet} :
      StarOnly z → Theorem (z ++ P :: Q :: z)
  | Production {x y z s : List Alphabet} : StarOnly x → StarOnly y → StarOnly z →
      Theorem s → s = x ++ P :: (y ++ Q :: z) →
      Theorem (x ++ P :: (y ++ star :: Q :: (z ++ [star])))

-- Helper: A list of stars is `StarOnly`.
theorem replicate_staronly (n : Nat) : StarOnly (List.replicate n star) := by
  induction n with
  | zero => simp [StarOnly.base]
  | succ => simp [← List.replicate_append_replicate, StarOnly.cons, *]

-- Helper: A `StarOnly` list is a replicate of its length.
theorem staronly_replicate {z : List Alphabet} (h : StarOnly z) :
    List.replicate z.length star = z := by
  induction h with
  | base => simp
  | cons _ _ ih => simp [← List.replicate_append_replicate, ih]

-- Helper: Equal `StarOnly` sequence using the same separator have equal star prefix lengths.
theorem replicate_eq_length {x y z: List Alphabet} {sep : Alphabet} {a: Nat} (h : sep ≠ star)
    (hx : StarOnly x) : List.replicate a star ++ sep :: y = x ++ sep :: z → x.length = a := by
  intro h_eq
  replace hx := staronly_replicate hx

  apply Classical.byContradiction
  intro h_neg
  by_cases h_cond : x.length < a
  . have h_val : (x ++ sep :: z)[x.length]? = some star := by
      simp [← h_eq, List.getElem?_append, h_cond]
    have h_val_neg : (x ++ sep :: z)[x.length]? = some sep := by simp
    simp at h_val
    contradiction
  . replace h_cond : a < x.length := by omega
    have h_val : (x ++ sep :: z)[a]? = some sep := by simp [← h_eq]
    have h_val_neg : (x ++ sep :: z)[a]? = some star := by
      rw [← hx]  -- simplify later cause error after `h_cond` supplied
      simp [List.getElem?_append, h_cond]
    simp [h_val] at h_val_neg
    contradiction

def f (m n : Nat) : Nat := m + n

inductive Model : Nat × Nat × Nat → Type where
  | pqpred {m n : Nat} : Model (m, n, f m n)

def fwd {s : List Alphabet} (h : Theorem s) : Σ m : Nat × Nat × Nat, Model m :=
  match h with
  | .Axiom _ => by
    rename_i z _
    exact ⟨⟨z.length, 0, z.length⟩, .pqpred⟩
  | .Production _ _ _ _ _ => by
    rename_i x y _ _ _ _ _ _ _  -- `y` shorter by `1` star in parameters
    exact ⟨⟨x.length, y.length + 1, f x.length y.length + 1⟩, .pqpred⟩

def bwd {m n o : Nat} (model : Model (m, n, o)) : Σ s : List Alphabet, Theorem s :=
  ⟨List.replicate m star ++ P :: (List.replicate n star ++ Q :: List.replicate o star), by
    cases model
    unfold f
    induction n
    . apply Theorem.Axiom
      exact replicate_staronly m
    . rename_i n h
      simp [← List.replicate_append_replicate]
      simp [← List.append_assoc]  -- combined with previous `simp` gives undesired form
      exact Theorem.Production (replicate_staronly m) (replicate_staronly n)
        (replicate_staronly (m + n)) h (by rfl)
  ⟩

def isomorphism : (a b c : Nat) → (p : Model (a, b, c)) →
    Σ' s : List Alphabet, Σ' p2 : Theorem s, (bwd p).1 = s ∧ (fwd p2).1 = (a, b, c) :=
  fun a b c => fun p =>
    let bw := bwd p
    ⟨bw.1, bw.2, by
      cases p
      constructor
      . simp [bw]
      . unfold fwd
        split
          <;> simp
          <;> rename_i  h₁ h₂
          <;> simp [bw, bwd] at h₁  -- expand `bw, bwd`
          <;> unfold f at *
        . rename_i _ _ z hz
          have ha : z.length = a := replicate_eq_length (by simp) hz h₁
          rw [← staronly_replicate hz] at h₁  -- `simp` will recursion
          simp [ha] at h₁
          conv at h₁ =>
            right
            change [] ++ Q :: List.replicate a star
            rw [← List.replicate_zero (a := star)]
          have hb : (List.replicate 0 star).length = b := replicate_eq_length (by simp)
            (StarOnly.base) h₁
          simp at hb
          simp +arith [ha, hb]
        . rename_i _ _ x y z s hx hy hz hs s_eq
          have ha : x.length = a := replicate_eq_length (by simp) hx h₁
          rw [← staronly_replicate hx] at h₁
          simp [ha] at h₁
          rw [← staronly_replicate hy] at h₁
          conv at h₁ =>
            right
            right
            change List.replicate 1 star ++ Q :: (z ++ [star])
          rw [← List.append_assoc, List.replicate_append_replicate] at h₁
          have hb : (List.replicate (y.length + 1) star).length = b :=
            replicate_eq_length (by simp) (replicate_staronly (y.length + 1)) h₁
          simp at hb
          simp +arith [ha, hb]
    ⟩
