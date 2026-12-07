import Refl.OT.Hull
import Refl.OT.Seq

/-!
# The interface of `OT` used by §§4–5

Downstream files (`Refl.RS`, `Refl.Deriv`, `Refl.CutElim`) should only need what is
exported here. Add lemmas as the cut-elimination proofs demand them, each with a
paper reference.
-/

namespace Arai

open Term

variable {N : ℕ}

/-- The sequence `ζ⃗(a)` of Lemma 5.1: `0⃗ * (γ + a)` when `π = 𝕂`, otherwise
`ζ_k(a) = ξ_k + Λ^{ξ_{k+1}}(γ + a)`, `ζᵢ(a) = ξᵢ` for `i < k`, zero above. TODO. -/
def zeta (N : ℕ) (π : Term) (k : ℕ) (ξ : List Term) (γ a : Term) : List Term := sorry

/-- `ψ_π(b) < π` for `ψ_π(b) ∈ OT`. -/
theorem psi_lt_pi {ν : List Term} {π b : Term} (h : (Term.psiL ν π b).isOT N) :
    Term.psiL ν π b < π := sorry

/-- Monotonicity of `ψ_π` in its argument under hull conditions
(used for `β(a₀, κ) < β(a₁, κ)` in Lemma 5.1). -/
theorem psi0_lt_psi0 {π a₀ a₁ : Term} {Θ : Finset Term}
    (h₀ : a₀ ∈ H N a₁ Θ) (hlt : a₀ < a₁) (hπ : π ∈ H N a₁ Θ) :
    psi0 N π a₀ < psi0 N π a₁ := sorry

/-- Prop 3.5.1: `β = ψ^ν⃗_π(b)` with `π = ψ^ξ⃗_κ(a)` implies `a < b`. -/
theorem psi_arg_lt {ν ξ : List Term} {κ a b : Term}
    (h : (Term.psiL ν (Term.psiL ξ κ a) b).isOT N) : a < b := sorry

/-- Prop 3.5.2: `max K(ν⃗) ≤ a` for `ψ^ν⃗_π(a) ∈ OT`. -/
theorem compsSeq_le_arg {ν : List Term} {π a : Term} (h : (Term.psiL ν π a).isOT N) :
    ∀ c ∈ compsSeq ν, c ≤ a := sorry

/-- Prop 3.2: sequences of Mahlo terms are in `SD`. -/
theorem SD_of_isOT {ν : List Term} {π a : Term} (h : (Term.psiL ν π a).isOT N) :
    SD N ν := sorry

end Arai
