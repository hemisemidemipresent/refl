import Mathlib.Order.Basic
import Mathlib.Order.WellFounded
import Mathlib.Data.Finset.Basic
import Refl.OT.Term

/-!
# The syntactic order on `OT` (Lemma 3.4) and the notation system `OT`

`Term.lt`, `Term.Kδ` and `Term.isOT` are mutually recursive on term size (`ℓα`).
They are to be written as **one** function on a sum type with `termination_by` size.

**Lemma 3.4's clauses are the definition of `<`.** The paper only justifies them
semantically (Prop. 2.19, under a `Π¹_{N-2}`-indescribable cardinal, beyond Lean's strength),
so transitivity and trichotomy must be proved syntactically here (`lt_trans'`, …).
Test the definition with `#eval`/Plausible before proving anything (see `ERRATA.md`).
-/

namespace Arai

namespace Term

/-- The order of Lemma 3.4 (on raw terms; meaningful on `OT ∪ E`). TODO. -/
def lt : Term → Term → Bool := sorry

/-- `K_δ(α)` (Def 3.1). TODO, simultaneously with `lt`. -/
def Kδ (δ α : Term) : Finset Term := sorry

/-- `α ∈ OT` (Def 3.1.2). TODO, simultaneously with `lt`. Depends on `N` via the
sequence clauses (h), (i). -/
def isOT (N : ℕ) : Term → Bool := sorry

/-- `ξ ∈ E` (Def 3.1.1). TODO. -/
def isE (N : ℕ) : Term → Bool := sorry

instance : LT Term := ⟨fun x y => x.lt y = true⟩
instance : LE Term := ⟨fun x y => x = y ∨ x < y⟩
instance : DecidableRel (α := Term) (· < ·) := fun x y => inferInstanceAs (Decidable (x.lt y = true))
instance : DecidableRel (α := Term) (· ≤ ·) := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Natural (commutative) sum `α # β` on normal forms. TODO. -/
def nadd : Term → Term → Term := sorry

/-- Finite sets compare below an ordinal: `K < β`. -/
def AllLt (S : Finset Term) (β : Term) : Prop := ∀ x ∈ S, x < β

end Term

open Term

/-- The notation system. -/
def OT (N : ℕ) := {t : Term // t.isOT N = true}

namespace OT

variable {N : ℕ}

instance : LT (OT N) := ⟨fun x y => x.1 < y.1⟩
instance : LE (OT N) := ⟨fun x y => x.1 ≤ y.1⟩

theorem lt_irrefl' (x : OT N) : ¬ x < x := sorry
theorem lt_trans' {x y z : OT N} : x < y → y < z → x < z := sorry
theorem lt_trichotomy' (x y : OT N) : x < y ∨ x = y ∨ y < x := sorry

instance : DecidableEq (OT N) := fun x y => decidable_of_iff (x.1 = y.1) Subtype.ext_iff.symm
instance : DecidableRel (α := OT N) (· < ·) := fun x y => inferInstanceAs (Decidable (x.1 < y.1))
instance : DecidableRel (α := OT N) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (x.1 ≤ y.1))

instance : LinearOrder (OT N) where
  le_refl x := Or.inl rfl
  le_trans x y z := by
    rintro (h | h) (h' | h')
    · exact Or.inl (h.trans h')
    · exact (Subtype.ext h : x = y) ▸ Or.inr h'
    · exact (Subtype.ext h' : y = z) ▸ Or.inr h
    · exact Or.inr (lt_trans' (x := x) (y := y) (z := z) h h')
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (h' | h')
      · exact lt_irrefl' x (Subtype.ext h' ▸ h)
      · exact lt_irrefl' x (lt_trans' (x := x) (y := y) (z := x) h h')
    · rintro ⟨h | h, h'⟩
      · exact absurd (Or.inl h.symm) h'
      · exact h
  le_antisymm x y := by
    rintro (h | h) (h' | h')
    · exact Subtype.ext h
    · exact Subtype.ext h
    · exact Subtype.ext h'.symm
    · exact absurd (lt_trans' (x := x) (y := y) (z := x) h h') (lt_irrefl' x)
  le_total x y := by
    rcases lt_trichotomy' x y with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr h)
  toDecidableLE := inferInstance

end OT

/-- **The one non-finitary assumption** (DESIGN.md §2): `OT` is well-founded.

It cannot be obtained from the paper's §2 inside Lean. It is used *inside* cut elimination
(main induction on `π` in Lemma 5.2; induction on heights after Inversion in Lemmas 5.1/5.2).
To be discharged later by formalizing the syntactic well-foundedness proof (Arai, ref. [5]). -/
class OTWellFounded (N : ℕ) : Prop where
  wf : WellFoundedLT (OT N)

end Arai
