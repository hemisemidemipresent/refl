import Mathlib.Data.Set.Basic
import Refl.OT.Order

/-!
# Skolem hulls `H_γ(X)` (Def. 2.5.1, read syntactically)

An inductive predicate, so the operator laws (`X ⊆ H(X)`, `Y ⊆ H(X) → H(Y) ⊆ H(X)`) are
free. The semantic side conditions of Def 2.5.1 (e)–(g) (`π ∈ Mh^b_2(ξ⃗)`) are replaced by
"the ψ-term is in `OT`". `hull_iff_Kδ` (Prop 3.3) bridges to the `K_δ` characterization
that §§4–5 use as the definition (`α ∈ H_a(β) :⇔ K_β(α) < a`).

The constructors are intended as an Aesop rule set for discharging hull side conditions.
-/

namespace Arai

open Term

inductive Hull (N : ℕ) (γ : Term) (X : Set Term) : Term → Prop
  | base {x : Term} : x ∈ X → Hull N γ X x
  | zero : Hull N γ X .zero
  | K : Hull N γ X .K
  | add {x y : Term} : Hull N γ X x → Hull N γ X y → (Term.add x y).isOT N →
      Hull N γ X (.add x y)
  | omega {x : Term} : Hull N γ X x → (Term.omega x).isOT N → Hull N γ X (.omega x)
  | phi {x y : Term} : Hull N γ X x → Hull N γ X y → (Term.phi x y).isOT N →
      Hull N γ X (.phi x y)
  | Omega {x : Term} : Hull N γ X x → (Term.Omega x).isOT N → Hull N γ X (.Omega x)
  /-- ψ-clauses (d)–(g): components in the hull, collapsing argument `b < γ`. -/
  | psi {ν : List Term} {π b : Term} : Hull N γ X π → Hull N γ X b →
      (∀ c ∈ compsSeq ν, Hull N γ X c) → b < γ → (Term.psiL ν π b).isOT N →
      Hull N γ X (.psiL ν π b)

namespace Hull

variable {N : ℕ} {γ : Term}

theorem subset {X : Set Term} : X ⊆ {x | Hull N γ X x} := fun _ hx => base hx

theorem mono_set {X Y : Set Term} (h : Y ⊆ {x | Hull N γ X x}) :
    {x | Hull N γ Y x} ⊆ {x | Hull N γ X x} := by
  intro x hx
  induction hx with
  | base hx => exact h hx
  | zero => exact zero
  | K => exact K
  | add _ _ ho ih₁ ih₂ => exact add ih₁ ih₂ ho
  | omega _ ho ih => exact omega ih ho
  | phi _ _ ho ih₁ ih₂ => exact phi ih₁ ih₂ ho
  | Omega _ ho ih => exact Omega ih ho
  | psi _ _ _ hb ho ihπ ihb ihc => exact psi ihπ ihb ihc hb ho

/-- Larger collapsing bound gives a larger hull (needs `lt_trans` on `OT`). -/
theorem mono_ord {X : Set Term} {γ γ' : Term} (hγ : γ ≤ γ') {x : Term} :
    Hull N γ X x → Hull N γ' X x := sorry

/-- Prop 2.6: `b + c ∈ H ⇒ c ∈ H`, `ω^c ∈ H ⇒ c ∈ H`. -/
theorem of_add {X : Set Term} {b c : Term} : Hull N γ X (.add b c) → Hull N γ X c := sorry

/-- Prop 3.3: `α ∈ H_γ(δ) ↔ K_δ(α) < γ`. -/
theorem hull_iff_Kδ {α δ : Term} :
    Hull N γ {β | β < δ} α ↔ AllLt (Kδ δ α) γ := sorry

end Hull

/-- `H_γ[Θ]` as a set. -/
abbrev H (N : ℕ) (γ : Term) (Θ : Finset Term) : Set Term := {x | Hull N γ (↑Θ) x}

end Arai
