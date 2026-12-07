import Plausible
import Refl.OT.Order

/-!
# Randomized property tests for the order on `OT`

Random raw terms are filtered by `isOT`, so most samples are discarded; the properties are
still useful smoke tests for `Term.lt`. If rejection rates get too high, replace the
derived generator by one that builds terms in normal form.

Built by `scripts/check.sh` only once `Term.lt` is implemented.
-/

namespace Arai.Test

open Plausible Term

deriving instance Arbitrary for Term

instance : Shrinkable Term := ⟨fun _ => []⟩

/-- Tests use `N = 4`. -/
abbrev N' : ℕ := 4

def irreflexive : Lean.CoreM Unit :=
  Testable.check (∀ x : Term, x.isOT N' = true → x.lt x = false)

def asymmetric : Lean.CoreM Unit :=
  Testable.check (∀ x y : Term, x.isOT N' = true → y.isOT N' = true →
    x.lt y = true → y.lt x = false)

def transitive : Lean.CoreM Unit :=
  Testable.check (∀ x y z : Term, x.isOT N' = true → y.isOT N' = true → z.isOT N' = true →
    x.lt y = true → y.lt z = true → x.lt z = true)

def trichotomous : Lean.CoreM Unit :=
  Testable.check (∀ x y : Term, x.isOT N' = true → y.isOT N' = true →
    x = y ∨ x.lt y = true ∨ y.lt x = true)

#eval irreflexive
#eval asymmetric
#eval transitive
#eval trichotomous

end Arai.Test
