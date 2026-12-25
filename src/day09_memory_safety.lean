-- Show that this memory-management language preserves the condition
-- that unique-tagged memory cells are indeed unique

-- Memory cells can be tagged either unique or aliased
inductive Uniqueness : Type where
  | unique
  | aliased

open Uniqueness

-- Stores have memory cells stored by address, for which you can look
-- up a uniqueness tag and optionally, a reference to another cell
structure Store : Type where
  σ_uniq : Nat → Uniqueness
  σ_ref : Nat → Option Nat

-- Update a lookup function with a new binding
def update {A : Type} (f : Nat → A) (m : Nat) (v : A) : Nat → A :=
  fun n => if m = n then v else f n

-- Condition for one memory address to point to another
def Pointer (r : Nat → Option Nat) (m n : Nat) : Prop :=
  r m = some n

-- Condition that unique-tagged cells have a unique pointer to them
def Unique : Store → Prop
  | ⟨u, r⟩ => ∀ (m n p : Nat),
      u p = unique →
      Pointer r m p →
      Pointer r n p →
      m = n

-- Language operations
inductive Step : Store → Store → Prop where

  -- Turn unique cells to aliased ones
  | alias {u : Nat → Uniqueness} {r : Nat → Option Nat} {m : Nat} :
      Step ⟨u, r⟩ ⟨update u m aliased, r⟩

  -- If a cell isn't being pointed to, it can be freshly allocated
  | alloc {u : Nat → Uniqueness} {r : Nat → Option Nat} {n : Nat} :
      (∀ m, ¬ Pointer r m n) →
      Step ⟨u, r⟩ ⟨update u n unique, update r n none⟩

  -- Cells can be rewritten to point to aliased cells, or unique
  -- cells with no pointer to them
  | write {u : Nat → Uniqueness} {r : Nat → Option Nat} {m n : Nat} :
      (u n = unique → ∀ p, ¬ Pointer r p n) →
      Step ⟨u, r⟩ ⟨u, update r m (some n)⟩

infix:50 " —→ " => Step


-- Challenges

-- `alias` preserves the uniqueness property
theorem alias_unique {u : Nat → Uniqueness} {r : Nat → Option Nat} {m : Nat}
    (uniq_σ : Unique ⟨u, r⟩) :
    Unique ⟨update u m aliased, r⟩ := by
  simp [Unique] at *
  intro m' n p hu h₁ h₂
  specialize uniq_σ m' n p
  simp [update] at hu
  by_cases h : m = p
    <;> simp [h] at hu
  . exact uniq_σ hu h₁ h₂

-- `alloc` preserves the uniqueness property
theorem alloc_unique {u : Nat → Uniqueness} {r : Nat → Option Nat} {n : Nat}
    (uniq_σ : Unique ⟨u, r⟩)
    (empty_to_n : ∀ (m : Nat), ¬ Pointer r m n) :
    Unique ⟨update u n unique, update r n none⟩ := by
  simp [Unique] at *
  intro m n' p hu h₁ h₂
  simp [Pointer] at h₁ h₂
  by_cases hp : n = p
    <;> by_cases hm : n = m
    <;> by_cases hn : n = n'
    <;> simp [update, hp, hm, hn] at hu h₁ h₂
  . simp [hm, ← hn]  -- by construction, still contradictory like next 3
  . obtain ⟨hpm, _⟩ := h₁
    simp [← hm, hp] at hpm
  . obtain ⟨hpn, _⟩ := h₂
    simp [← hn, hp] at hpn
  . obtain ⟨hpm, h₁⟩ := h₁
    change Pointer r m p at h₁
    rw [← hp] at h₁
    specialize empty_to_n m
    contradiction
  . change Pointer r m p at h₁  -- only valid case
    change Pointer r n' p at h₂
    specialize uniq_σ m n' p
    exact uniq_σ hu h₁ h₂

-- `write` preserves the uniqueness property
theorem write_unique {u : Nat → Uniqueness} {r : Nat → Option Nat} {m n : Nat}
    (uniq_σ : Unique ⟨u, r⟩)
    (uniq_empty_to_n : u n = unique → ∀ p, ¬ Pointer r p n) :
    Unique ⟨u, update r m (some n)⟩ := by
  simp [Unique] at *
  intro m' n' p hp h₁ h₂
  simp [Pointer] at h₁ h₂
  by_cases hm : m = m'
    <;> by_cases hn : m = n'
    <;> simp [update, hm] at h₁
    <;> simp [update, hn] at h₂
  . rw [hm] at hn  -- by construction, still contradictory like next 2
    exact hn
  . rw [← h₁] at hp h₂
    change Pointer r n' n at h₂
    have empty_to_n : ∀ (p : Nat), ¬Pointer r p n := uniq_empty_to_n hp
    specialize empty_to_n n'
    contradiction
  . rw [← h₂] at hp h₁
    change Pointer r m' n at h₁
    have empty_to_n : ∀ (p : Nat), ¬Pointer r p n := uniq_empty_to_n hp
    specialize empty_to_n m'
    contradiction
  . change Pointer r m' p at h₁  -- only valid case
    change Pointer r n' p at h₂
    specialize uniq_σ m' n' p
    exact uniq_σ hp h₁ h₂

-- The whole language preserves the uniqueness property
theorem preservation {σ σ' : Store}
    (uniq_σ : Unique σ)
    (step : σ —→ σ') :
    Unique σ' := by
  cases step
  . exact alias_unique uniq_σ
  . rename_i empty_to_n
    exact alloc_unique uniq_σ empty_to_n
  . rename_i uniq_empty_to_n
    exact write_unique uniq_σ uniq_empty_to_n
