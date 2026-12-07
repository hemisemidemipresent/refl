import Refl.KP.Calculus
import Refl.Deriv.Lemmas

/-!
# Embedding `KPΠ_N` into the controlled calculus (Lemmas 4.13, 4.14)
-/

namespace Arai

open Term

/-- Translate a KP-sequent in context `n` under an RS-environment (unbounded quantifiers
range over `L_𝕂`). -/
noncomputable def embedSeq {n : ℕ} (Γ : Finset (Formula n)) (env : Fin n → RSTerm) : Sequent :=
  Γ.image fun φ => .clo φ env .K

/-- Lemma 4.14 (embedding). Heights `𝕂·2 + k`, cut rank `𝕂 + m` (written with `add`). -/
theorem embedding {N n : ℕ} {Γ : Finset (Formula n)} (h : KPDeriv N Γ) :
    ∃ m k : ℕ, ∀ (γ : Term) (env : Fin n → RSTerm), (∀ i, env i ∈ Tm .K) →
      Deriv N γ (Finset.univ.biUnion fun i => (env i).ords)
        (Nat.rec (.add .K .K) (fun _ t => .add t one) k)
        (Nat.rec .K (fun _ t => .add t one) m) (embedSeq Γ env) := sorry

end Arai
