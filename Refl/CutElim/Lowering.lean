import Refl.Deriv.Lemmas

/-!
# Lemma 5.1: lowering `Π_{k+1}`-reflection to `κ`

Proof plan (one Lean lemma per paper case; the main proof only dispatches):
* Case 1: last rule `rfl(π, k+1, ξ⃗, ν⃗)` — the real work;
* Case 2: `rfl(π, j, …)`, `j < k+1`;
* Cases 3, 5, 7, 8 and "others": pass-through via `Deriv.transport`;
* Cases 4, 6: `⋀`/`⋁` on `∀x∈L_π`, `∃x∈L_π`.

Induction on the height `a` needs `OTWellFounded` (Inversion produces non-subderivations).
-/

namespace Arai

open Term

variable {N : ℕ}

/-- Hypotheses on `π, k, ξ⃗` in Lemma 5.1: `π = 𝕂 → ξ⃗ = 0⃗ ∧ k = N-1`, otherwise
`ξ⃗ = (ξ₂,…,ξ_{k+1}) * 0⃗`, `ξ_{k+1} ≠ 0`, `ξᵢ ≤sp mᵢ(π)`; `ξ⃗ ∈ SD`. TODO. -/
def Lemma51Hyp (N : ℕ) (π : Term) (k : ℕ) (ξ : List Term) : Prop := sorry

theorem lemma_5_1 [OTWellFounded N] {π γ a c κ : Term} {k : ℕ} {ξ : List Term}
    {Θ : Finset Term} {Γ : Sequent}
    (hπ : π.isMahlo) (hξ : Lemma51Hyp N π k ξ) (hk : 2 ≤ k ∧ k ≤ N - 1)
    (hκ : κ ∈ resolvent N (zeta N π k ξ γ a) π γ Θ)
    (d : Deriv N γ Θ a π Γ)
    (hctrl : ∀ x ∈ insert γ (insert π (compsSeq ξ).toFinset), x ∈ H N γ Θ)
    (hΘ : ∀ θ ∈ Θ, θ < π)
    (hΓ : ∀ A ∈ Γ, A.IsPiAt (k + 1) π)
    (hc : nadd (nadd γ a) κ < c) :
    Deriv N c (insert κ Θ) (psi0 N π (nadd (nadd γ a) κ)) κ (Γ.image (Sentence.restrict κ π)) :=
  sorry

end Arai
