import Refl.OT.Order

/-!
# Relations on E-terms and sequences (Def. 2.1, 2.15, 2.17, 2.20)

All syntactic. Bodies are TODO.
-/

namespace Arai.Term

/-- `ζ ≤pt ξ`: `ζ` is a part (head segment) of `ξ` (Def 2.1.4). -/
def lePt (ζ ξ : Term) : Prop := sorry

/-- `ζ <sd ξ`: step-down (Def 2.1.8). -/
def ltSd (ζ ξ : Term) : Prop := sorry

/-- `ζ ≤sp ξ :⇔ ∃μ ≤pt ξ, ζ ≤sd μ` (Def 2.1.10). -/
def leSp (ζ ξ : Term) : Prop := sorry

/-- `ν⃗ * 0⃗ < ξ` (Def 2.1.6). -/
def seqLt (ν : List Term) (ξ : Term) : Prop := sorry

/-- `ν⃗ * 0⃗ <sd ξ` (Def 2.1.9). -/
def seqLtSd (ν : List Term) (ξ : Term) : Prop := sorry

/-- `ν⃗ <sp ξ` (Def 2.1.11). -/
def seqLtSp (ν : List Term) (ξ : Term) : Prop := sorry

/-- `ν⃗ <lx,k ξ⃗` (Def 2.17). -/
def ltLx (k : ℕ) (ν ξ : List Term) : Prop := sorry

/-- Irreducible sequences (Def 2.15). -/
def Irreducible (ξ : List Term) : Prop := sorry

/-- The class `SD` of sequences (Def 2.20). -/
def SD (N : ℕ) (ξ : List Term) : Prop := sorry

theorem SD.irreducible {N : ℕ} {ξ : List Term} : SD N ξ → Irreducible ξ := sorry -- Prop 2.21.4

end Arai.Term
