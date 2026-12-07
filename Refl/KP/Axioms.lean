import Refl.Syntax.Formula

/-!
# The theory `KPΠ_N`

Kripke–Platek set theory with infinity plus the `Π_N`-reflection schema,
as an inductive predicate on sentences. Schema instances are universal closures.

The concrete axiom formulas are still `sorry` (TODO).
-/

namespace Arai

namespace Ax

/-- Universal closure of a formula in context `n`. -/
def closure : {n : ℕ} → Formula n → Formula 0
  | 0, φ => φ
  | _ + 1, φ => closure (.all φ)

def extensionality : Formula 0 := sorry
def pair : Formula 0 := sorry
def union : Formula 0 := sorry
def infinity : Formula 0 := sorry
/-- `∀ params. ∀a ∃b ∀x (x∈b ↔ x∈a ∧ φ(x))` for `Δ₀` `φ`; last two variables are `a`, `x`. -/
def separation {n : ℕ} (φ : Formula (n + 1)) : Formula 0 := sorry
/-- `∀ params. ∀a (∀x∈a ∃y φ → ∃b ∀x∈a ∃y∈b φ)` for `Δ₀` `φ`. -/
def collection {n : ℕ} (φ : Formula (n + 2)) : Formula 0 := sorry
/-- `∈`-induction schema. -/
def foundation {n : ℕ} (φ : Formula (n + 1)) : Formula 0 := sorry
/-- `∀ params. A → ∃z (z transitive ∧ A^z)`. -/
def reflection {n : ℕ} (φ : Formula n) : Formula 0 := sorry

end Ax

inductive KPAxiom (N : ℕ) : Formula 0 → Prop
  | ext : KPAxiom N Ax.extensionality
  | pair : KPAxiom N Ax.pair
  | union : KPAxiom N Ax.union
  | infinity : KPAxiom N Ax.infinity
  | sep {n : ℕ} (φ : Formula (n + 1)) : φ.IsDelta0 → KPAxiom N (Ax.separation φ)
  | coll {n : ℕ} (φ : Formula (n + 2)) : φ.IsDelta0 → KPAxiom N (Ax.collection φ)
  | found {n : ℕ} (φ : Formula (n + 1)) : KPAxiom N (Ax.foundation φ)
  | refl {n : ℕ} (φ : Formula n) : IsPi N φ → KPAxiom N (Ax.reflection φ)

end Arai
