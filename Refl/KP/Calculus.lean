import Mathlib.Data.Finset.Image
import Refl.KP.Axioms

/-!
# Finitary Tait calculus for `KPΠ_N`

One-sided sequents of formulas in a common context `n`. The `∀`-rules move to context
`n + 1` and weaken the side formulas, so there is no eigenvariable bookkeeping.
-/

namespace Arai

/-- `KPDeriv N Γ`: the sequent `Γ` (in context `n`) is derivable in `KPΠ_N`. -/
inductive KPDeriv (N : ℕ) : {n : ℕ} → Finset (Formula n) → Prop
  | ax {n : ℕ} {Γ : Finset (Formula n)} {i j : Fin n} :
      .mem i j ∈ Γ → .nmem i j ∈ Γ → KPDeriv N Γ
  | nonlog {n : ℕ} {Γ : Finset (Formula n)} (φ : Formula 0) :
      KPAxiom N φ → φ.rename Fin.elim0 ∈ Γ → KPDeriv N Γ
  | and {n : ℕ} {Γ : Finset (Formula n)} {φ ψ : Formula n} : .and φ ψ ∈ Γ →
      KPDeriv N (insert φ Γ) → KPDeriv N (insert ψ Γ) → KPDeriv N Γ
  | orL {n : ℕ} {Γ : Finset (Formula n)} {φ ψ : Formula n} : .or φ ψ ∈ Γ →
      KPDeriv N (insert φ Γ) → KPDeriv N Γ
  | orR {n : ℕ} {Γ : Finset (Formula n)} {φ ψ : Formula n} : .or φ ψ ∈ Γ →
      KPDeriv N (insert ψ Γ) → KPDeriv N Γ
  /-- `Γ↑, x ∉ vᵢ, φ(x) ⟹ Γ, ∀x∈vᵢ φ` -/
  | ball {n : ℕ} {Γ : Finset (Formula n)} {i : Fin n} {φ : Formula (n + 1)} : .ball i φ ∈ Γ →
      KPDeriv N (insert φ (insert (.nmem (Fin.last n) i.castSucc) (Γ.image Formula.shift))) →
      KPDeriv N Γ
  /-- `Γ, vⱼ ∈ vᵢ` and `Γ, φ(vⱼ)` ⟹ `Γ, ∃x∈vᵢ φ` -/
  | bex {n : ℕ} {Γ : Finset (Formula n)} {i j : Fin n} {φ : Formula (n + 1)} : .bex i φ ∈ Γ →
      KPDeriv N (insert (.mem j i) Γ) → KPDeriv N (insert (φ.inst j) Γ) → KPDeriv N Γ
  | all {n : ℕ} {Γ : Finset (Formula n)} {φ : Formula (n + 1)} : .all φ ∈ Γ →
      KPDeriv N (insert φ (Γ.image Formula.shift)) → KPDeriv N Γ
  | ex {n : ℕ} {Γ : Finset (Formula n)} {j : Fin n} {φ : Formula (n + 1)} : .ex φ ∈ Γ →
      KPDeriv N (insert (φ.inst j) Γ) → KPDeriv N Γ
  | cut {n : ℕ} {Γ : Finset (Formula n)} (φ : Formula n) :
      KPDeriv N (insert φ Γ) → KPDeriv N (insert φ.neg Γ) → KPDeriv N Γ

end Arai
