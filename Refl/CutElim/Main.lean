import Refl.CutElim.Embedding
import Refl.CutElim.Collapsing

/-!
# Theorem 1.1 (syntactic form)

A provable `Σ₁(Ω)` sentence has a cut-free derivation of `θ^{(α,Ω)}` of height `α` for
`α = ψ_Ω(ω_n(𝕂+1))`. Cut rank `0` excludes `rfl` and `(Ω ∈ M₂)`.
The semantic corollary `L_α ⊨ θ` needs the constructible hierarchy (not in mathlib) and an
interpretation of `OT ∩ Ω`; it is a separate, optional layer.

OPEN (DESIGN.md §1): how `θ^{L_Ω}` is expressed in the language of `KPΠ_N`
(`relOmega`: relativization to the definable `L_{ω₁^CK}`) and how the embedding
sends it to `clo φ _ Ω`.
-/

namespace Arai

open Term

/-- `φ^{L_Ω}` as a KP formula. TODO (open design point). -/
def Formula.relOmega (φ : Formula 0) : Formula 0 := sorry

theorem theorem_1_1 {N : ℕ} [OTWellFounded N] (hN : 3 ≤ N) (φ : Formula 0) (hφ : IsSigma 1 φ)
    (h : KPDeriv N {φ.relOmega}) :
    ∃ n : ℕ,
      Deriv N (omegaTower n (.add .K one)) ∅ (psi0 N Om (omegaTower n (.add .K one))) .zero
        {.clo φ Fin.elim0 (psi0 N Om (omegaTower n (.add .K one)))} :=
  sorry

end Arai
