import Refl.OT.Order

/-!
# Hand-checked facts about `Term.lt` and `Term.isOT`

Ground truth for the order of Lemma 3.4 (`paper/03-notation-system.md`). Every case cites
why it holds. `scripts/check.sh` builds this file only once `Term.lt` is implemented
(evaluating a `sorry` is an error).

Add a case whenever you fix a bug in `lt`/`isOT`, and whenever the paper states a
concrete inequality.
-/

namespace Arai.Test

open Term

/-- Tests use `N = 4` (the paper's running example, §1). -/
abbrev N : ℕ := 4

def two : Term := .add one one
def omega1 : Term := .phi .zero one               -- ω = φ01 (ω^β is only for β > 𝕂)
def Om2 : Term := .Omega two                     -- Ω₂
def psiOm (a : Term) : Term := psi0 N Om a       -- ψ_Ω(a)
def psiK (a : Term) : Term := psi0 N .K a        -- ψ_𝕂(a)

/-! ### Membership in `OT` (Def 3.1.2) -/

#guard Term.isOT N .zero
#guard Term.isOT N .K
#guard Term.isOT N one                      -- 3.1.2c: 1 = φ00, NF since 0 < 1
#guard Term.isOT N two                      -- 3.1.2b: 1 + 1, summands non-increasing
#guard Term.isOT N omega1
#guard Term.isOT N Om                       -- 3.1.2e: Ω₁, 1 ∈ OT ∩ 𝕂
#guard Term.isOT N (psiOm .zero)            -- 3.1.2f: π = Ω₁ regular, K_α(Ω₁, 0) = ∅ < 0
#guard Term.isOT N (psiK .zero)             -- 3.1.2f: π = 𝕂
#guard !Term.isOT N (.add one omega1)       -- 1 + ω is not in normal form (3.1.2b)
#guard !Term.isOT N (.Omega .K)             -- 3.1.2e needs β < 𝕂
#guard !Term.isOT N (.omega .zero)           -- 3.1.2d: ω^β needs β > 𝕂 (use φ0β)

/-! ### Order facts -/

#guard (Term.zero < one : Bool)
#guard (one < two : Bool)
#guard (two < omega1 : Bool)
#guard (omega1 < Om : Bool)
#guard (Om < Om2 : Bool)
#guard (Om < Term.K : Bool)
-- Lemma 3.4: Ω_α < ψ_{Ω_{α+1}}(a) < Ω_{α+1}, here α = 1
#guard (Om < psi0 N Om2 .zero : Bool)
#guard (psi0 N Om2 .zero < Om2 : Bool)
-- ψ_π(a) < π (Cor 2.12 / Prop 2.13; Lemma 3.4 clause 1 from the other side)
#guard (psiOm .zero < Om : Bool)
#guard (psiK .zero < Term.K : Bool)
-- 0 < ψ_Ω(0); ω < ψ_Ω(0) (ψ_Ω(0) is closed under +, ω^·)
#guard (Term.zero < psiOm .zero : Bool)
#guard (omega1 < psiOm .zero : Bool)
-- Lemma 3.4 clause 2: b < a, ψ_Ω(0) < Ω, K_{ψ_Ω(1)}({Ω, 0}) = ∅ < 1
#guard (psiOm .zero < psiOm one : Bool)
-- Lemma 3.4 clause 1: Ω ≤ ψ_𝕂(0)
#guard (psiOm one < psiK .zero : Bool)
#guard (Om < psiK .zero : Bool)

/-! ### Irreflexivity and asymmetry on the samples -/

def samples : List Term :=
  [.zero, one, two, omega1, Om, Om2, .K, psiOm .zero, psiOm one, psiK .zero, psi0 N Om2 .zero]

#guard samples.all fun x => !(x < x : Bool)
#guard samples.all fun x => samples.all fun y => !((x < y : Bool) && (y < x : Bool))
-- trichotomy on distinct samples
#guard samples.all fun x => samples.all fun y => x == y || (x < y : Bool) || (y < x : Bool)

end Arai.Test
