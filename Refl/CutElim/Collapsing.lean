import Refl.CutElim.Lowering

/-!
# Lemma 5.2: collapsing / eliminating reflection rules

Main induction on `π` (needs `OTWellFounded`: the IH is applied to `κ, ρ, τ⁺, ρ⁺`, which
are not subterms of `π`), subsidiary induction on `a`.
-/

namespace Arai

open Term

variable {N : ℕ}

/-- `â = γ # ω^{π+a+1}` -/
def lemma52Arg (γ π a : Term) : Term := nadd γ (.omega (.add (.add π a) one))

theorem lemma_5_2 [OTWellFounded N] {l π γ a : Term} {Θ : Finset Term} {Γ : Sequent}
    (hl : l.isRegular) (hlπ : l ≤ π)
    (hπ : ∀ i, 2 ≤ i → i < N → ∀ c ∈ comps (π.m i), c ∈ H N γ Θ)
    (hΓ : ∀ A ∈ Γ, A.IsSigmaAt 1 l)
    (d : Deriv N γ Θ a π Γ)
    (hctrl : ∀ x ∈ ({γ, l, π} : Finset Term), x ∈ H N γ Θ)
    -- (21)
    (h21 : ∀ ρ, l ≤ ρ → ρ ≤ π → ∀ e, ∀ θ ∈ Θ, θ < psi0 N ρ (nadd γ e)) :
    Deriv N (.add (lemma52Arg γ π a) one) Θ
      (psi0 N l (lemma52Arg γ π a)) (psi0 N l (lemma52Arg γ π a)) Γ :=
  sorry

end Arai
