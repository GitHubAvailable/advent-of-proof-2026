-- Show various intuitionistic logic judgements hold in Heyting algebras

-- The operations come first, so that the axioms can be stated with notation
class Operations (A : Type) where
  below   : A → A → Prop
  meet : A → A → A
  join : A → A → A
  bot  : A
  top  : A
  imp  : A → A → A

infix:50  " ⊑ "   => Operations.below
infixr:60 " ⇒ "   => Operations.imp
infixl:65 " ⊔ "   => Operations.join
infixl:70 " ⊓ "   => Operations.meet
notation "⊥"      => Operations.bot
notation "⊤"      => Operations.top

class HeytingAlgebra (A : Type) extends Operations A where
  -- Poset
  below_refl    : ∀ {x : A}, x ⊑ x
  below_antisymm : ∀ {x y : A}, x ⊑ y → y ⊑ x → x = y
  below_trans   : ∀ {x y z : A}, x ⊑ y → y ⊑ z → x ⊑ z

  -- Lattice operations
  meet_lb₁ : ∀ {x y : A}, (x ⊓ y) ⊑ x
  meet_lb₂ : ∀ {x y : A}, (x ⊓ y) ⊑ y
  meet_glb : ∀ {x y z : A}, z ⊑ x → z ⊑ y → z ⊑ (x ⊓ y)

  join_ub₁ : ∀ {x y : A}, x ⊑ (x ⊔ y)
  join_ub₂ : ∀ {x y : A}, y ⊑ (x ⊔ y)
  join_lub : ∀ {x y z : A}, x ⊑ z → y ⊑ z → (x ⊔ y) ⊑ z

  -- Boundedness
  bot_least    : ∀ {x : A}, ⊥ ⊑ x
  top_greatest : ∀ {x : A}, x ⊑ ⊤

  -- Exponentials
  imp_app   : ∀ {x y : A}, ((x ⇒ y) ⊓ x) ⊑ y
  imp_curry : ∀ {z x y : A}, (z ⊓ x) ⊑ y → z ⊑ (x ⇒ y)


-- Challenges

namespace Challenge
open HeytingAlgebra

variable {A : Type} [HeytingAlgebra A]

-- Helper lemma to turn equalities into inequalities
theorem eq_to_below {x y : A} (h : x = y) : x ⊑ y := by
  subst h
  exact below_refl

-- ⊓ is commutative
theorem meet_comm {p q : A} : p ⊓ q = q ⊓ p := by
  apply below_antisymm <;> exact meet_glb meet_lb₂ meet_lb₁

-- ⊓ is monotone (custom helper)
theorem meet_monotone {q r : A} (p : A) (h : q ⊑ r) : (p ⊓ q) ⊑ (p ⊓ r) := meet_glb meet_lb₁
  (below_trans meet_lb₂ h)

-- Triple negation elimination - ¬¬¬p ⊢ ¬p
theorem tne {p : A} : ((p ⇒ ⊥) ⇒ ⊥) ⇒ ⊥ ⊑ p ⇒ ⊥ := by
  apply imp_curry

  -- Bridge `p` and `¬¬p`
  have h₁ : ((p ⇒ ⊥) ⊓ p) ⊑ ⊥ := imp_app
  rw [meet_comm] at h₁
  replace h₁ : p ⊑ (p ⇒ ⊥) ⇒ ⊥ := imp_curry h₁

  -- Establish upper bound and connect
  have h₂ : (((p ⇒ ⊥) ⇒ ⊥) ⇒ ⊥) ⊓ ((p ⇒ ⊥) ⇒ ⊥) ⊑ ⊥ := imp_app
  have h₃ := meet_monotone (((p ⇒ ⊥) ⇒ ⊥) ⇒ ⊥) h₁
  exact below_trans h₃ h₂

-- ⊓ distributes over ⊔
theorem meet_distrib_join {p q r : A} : p ⊓ (q ⊔ r) = p ⊓ q ⊔ p ⊓ r := by
  apply below_antisymm
  . have h₁ : (p ⊓ q) ⊑ (p ⊓ q ⊔ p ⊓ r) := join_ub₁
    have h₂ : (p ⊓ r) ⊑ (p ⊓ q ⊔ p ⊓ r) := join_ub₂
    rw (occs := .pos [1]) [meet_comm] at h₁ h₂  -- overwrite the first only, default all
    replace h₁ : q ⊑ p ⇒ (p ⊓ q ⊔ p ⊓ r) := imp_curry h₁
    replace h₂ : r ⊑ p ⇒ (p ⊓ q ⊔ p ⊓ r) := imp_curry h₂
    have h₃ : (p ⇒ (p ⊓ q ⊔ p ⊓ r)) ⊓ p ⊑ p ⊓ q ⊔ p ⊓ r := imp_app
    apply below_trans (y := p ⊓ (p ⇒ (p ⊓ q ⊔ p ⊓ r)))  -- split to intermediate goals
    . exact meet_monotone p (join_lub h₁ h₂)
    . rw [meet_comm] at h₃
      exact h₃
  . have h₁ : (p ⊓ q) ⊑ (p ⊓ (q ⊔ r)) := meet_monotone p join_ub₁
    have h₂ : (p ⊓ r) ⊑ (p ⊓ (q ⊔ r)) := meet_monotone p join_ub₂
    exact join_lub h₁ h₂

end Challenge
