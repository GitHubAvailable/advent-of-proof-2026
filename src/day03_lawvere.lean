import Init.Data.Function
open Function (Surjective)

def ExistsNonFix (A : Type) : Type :=
  {f : A → A // ∀ x : A, x ≠ f x}

-- Challenges

theorem lawvere {A B : Type} (h₁ : ExistsNonFix B) (f : A → A → B) : ¬ Surjective f := by
  -- Proof by contradiction
  apply Classical.byContradiction  -- submission does not support import Mathlib
  intro h_contra
  simp at h_contra
  obtain ⟨g, hg⟩ := h₁

  -- Construct fixed point
  let h : A → B := fun x => g ((f x) x)
  specialize h_contra h
  obtain ⟨a, ha⟩ := h_contra
  have hg_neg : (f a) a = h a := by apply congrFun ha

  -- Derive contradiction
  specialize hg ((f a) a)  -- specialize requires h₁.property in context
  contradiction

theorem cantor {A : Type} (f : A → A → Bool) : ¬ Surjective f := by
  let g : ExistsNonFix Bool := ⟨fun x => ¬x, by simp⟩
  exact lawvere g f
