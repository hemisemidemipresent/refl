import Refl.Deriv.Basic

/-!
# Structural lemmas for controlled derivations (Lemmas 4.7–4.12)

Thanks to the generic rule shape, each is one main case plus (where the lemma acts on a
principal formula) the `⋁`/`⋀` cases.
-/

namespace Arai

open Term

variable {N : ℕ} {γ : Term}

/-- Inversion of the generic constructor. -/
theorem Deriv.cases {Θ : Finset Term} {a b : Term} {Γ : Sequent} (d : Deriv N γ Θ a b Γ) :
    ∃ r : Inf, (∀ x ∈ insert a Γ.ords, x ∈ H N γ Θ) ∧ RuleOK N γ Θ a b Γ r ∧
      (∀ i, r.ht i < a) ∧ ∀ i, Deriv N γ (Θ ∪ r.Θ' i) (r.ht i) b (Γ ∪ r.Δ i) := by
  cases d with
  | mk r h₁ h₂ h₃ h₄ => exact ⟨r, h₁, h₂, h₃, h₄⟩

/- TODO **Deriv.transport**: a map on sequents, heights and controls that preserves rule
instances lifts to derivations. Covers the pass-through cases of Lemmas 5.1 and 5.2. State it
once the first two pass-through cases are written. -/

/-- Lemma 4.7.1 (weakening). -/
theorem Deriv.weaken {γ' : Term} {Θ Θ₀ : Finset Term} {a a' b b' : Term} {Γ Δ : Sequent}
    (d : Deriv N γ Θ a b Γ) (hγ : γ ≤ γ') (ha : a ≤ a') (hb : b ≤ b')
    (hk : ∀ x ∈ insert a' Δ.ords, x ∈ H N γ' (Θ ∪ Θ₀)) :
    Deriv N γ' (Θ ∪ Θ₀) a' b' (Γ ∪ Δ) := sorry

/-- Lemma 4.7.2 (removing a controlled ordinal from `Θ`). -/
theorem Deriv.erase {Θ₁ : Finset Term} {c a b : Term} {Γ : Sequent}
    (d : Deriv N γ (insert c Θ₁) a b Γ) (hc : c ∈ H N γ Θ₁) : Deriv N γ Θ₁ a b Γ := sorry

/-- Lemma 4.8 (tautology). -/
theorem Deriv.taut {Γ : Sequent} {A : Sentence} :
    Deriv N γ (insert A Γ).ords (.add A.rank A.rank) .zero (insert A (insert A.neg Γ)) := sorry

/-- Lemma 4.9 (inversion). -/
theorem Deriv.inversion {Θ : Finset Term} {a b : Term} {Γ : Sequent} {A : Sentence}
    (d : Deriv N γ Θ a b Γ) (hA : A ∈ Γ) (hc : A.char.conn = .conj) {ι : Ix}
    (hι : ι ∈ A.char.J) : Deriv N γ (Θ ∪ ι.ords) a b (insert (A.char.inst ι) Γ) := sorry

/-- Lemma 4.10 (boundedness). -/
theorem Deriv.bounded {Θ : Finset Term} {a b c l : Term} {Γ : Sequent} {C : Sentence}
    (d : Deriv N γ Θ a c (insert C Γ)) (hC : C.IsSigmaAt 1 l) (hab : a ≤ b)
    (hb : b ∈ H N γ Θ) (hbl : b < l) : Deriv N γ Θ a c (insert (C.restrict b l) Γ) := sorry

/-- Lemma 4.11 (persistency). -/
theorem Deriv.persist {Θ : Finset Term} {a b c l : Term} {Γ : Sequent} {C : Sentence}
    (d : Deriv N γ Θ a c (insert (C.restrict b l) Γ)) (hC : C.IsSigmaAt 1 l) (hbl : b < l)
    (hl : l ∈ H N γ Θ) : Deriv N γ Θ a c (insert C Γ) := sorry

/-- Lemma 4.12 (predicative cut-elimination). -/
theorem Deriv.predCutElim {Θ : Finset Term} {a b c : Term} {Γ : Sequent}
    (d : Deriv N γ Θ b (.add c (.omega a)) Γ) (ha : a ∈ H N γ Θ)
    (hreg : ∀ ρ, ρ.isRegular → c < ρ → ¬ (.add c (.omega a) < ρ)) :
    Deriv N γ Θ (.phi a b) c Γ := sorry

end Arai
