import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Set-theoretic formulas in the language `{∈}`

Formulas are in negation normal form, scoped by the number `n` of free variables
(`Formula n`). Variables are **de Bruijn levels**: the variable bound by a quantifier in
`Formula n` is `Fin.last n`. With levels, an instance `A(b)` is obtained by `Fin.snoc env b`
(see `Refl.RS.Sentence`) and weakening is `Fin.castSucc`.

Bounded quantifiers are primitive, so `Δ₀` is a syntactic property. Equality is defined
(`Formula.eq`), as in Buchholz.

Design notes: `DESIGN.md` §1.
-/

namespace Arai

inductive Formula : ℕ → Type where
  | mem  {n : ℕ} (i j : Fin n) : Formula n
  | nmem {n : ℕ} (i j : Fin n) : Formula n
  | and  {n : ℕ} (φ ψ : Formula n) : Formula n
  | or   {n : ℕ} (φ ψ : Formula n) : Formula n
  /-- `∀x ∈ vᵢ. φ` -/
  | ball {n : ℕ} (i : Fin n) (φ : Formula (n + 1)) : Formula n
  /-- `∃x ∈ vᵢ. φ` -/
  | bex  {n : ℕ} (i : Fin n) (φ : Formula (n + 1)) : Formula n
  /-- unbounded `∀x. φ` -/
  | all  {n : ℕ} (φ : Formula (n + 1)) : Formula n
  /-- unbounded `∃x. φ` -/
  | ex   {n : ℕ} (φ : Formula (n + 1)) : Formula n
  deriving DecidableEq, Repr

namespace Formula

/-- Negation, by De Morgan. -/
def neg : {n : ℕ} → Formula n → Formula n
  | _, mem i j  => nmem i j
  | _, nmem i j => mem i j
  | _, and φ ψ  => or φ.neg ψ.neg
  | _, or φ ψ   => and φ.neg ψ.neg
  | _, ball i φ => bex i φ.neg
  | _, bex i φ  => ball i φ.neg
  | _, all φ    => ex φ.neg
  | _, ex φ     => all φ.neg

@[simp] theorem neg_neg {n : ℕ} (φ : Formula n) : φ.neg.neg = φ := by
  induction φ <;> simp [neg, *]

/-- Lift a renaming under a binder (de Bruijn levels: the new variable is `last`). -/
def liftRen {n m : ℕ} (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) (fun i => (f i).castSucc)

/-- Renaming of free variables. Covers weakening (`Fin.castSucc`) and
variable-for-variable substitution (`Fin.lastCases j id`). -/
def rename : {n m : ℕ} → (Fin n → Fin m) → Formula n → Formula m
  | _, _, f, mem i j  => mem (f i) (f j)
  | _, _, f, nmem i j => nmem (f i) (f j)
  | _, _, f, and φ ψ  => and (rename f φ) (rename f ψ)
  | _, _, f, or φ ψ   => or (rename f φ) (rename f ψ)
  | _, _, f, ball i φ => ball (f i) (rename (liftRen f) φ)
  | _, _, f, bex i φ  => bex (f i) (rename (liftRen f) φ)
  | _, _, f, all φ    => all (rename (liftRen f) φ)
  | _, _, f, ex φ     => ex (rename (liftRen f) φ)

/-- Weakening into a context with one more variable. -/
abbrev shift {n : ℕ} (φ : Formula n) : Formula (n + 1) := φ.rename Fin.castSucc

/-- Instantiate the last variable by the variable `j`. -/
abbrev inst {n : ℕ} (φ : Formula (n + 1)) (j : Fin n) : Formula n := φ.rename (Fin.lastCases j id)

/-- Defined equality: `vᵢ = vⱼ :≡ ∀x∈vᵢ (x∈vⱼ) ∧ ∀x∈vⱼ (x∈vᵢ)`. -/
def eq {n : ℕ} (i j : Fin n) : Formula n :=
  and (ball i (mem (Fin.last n) j.castSucc)) (ball j (mem (Fin.last n) i.castSucc))

/-- No unbounded quantifiers. -/
def IsDelta0 : {n : ℕ} → Formula n → Prop
  | _, mem _ _ | _, nmem _ _ => True
  | _, and φ ψ | _, or φ ψ => φ.IsDelta0 ∧ ψ.IsDelta0
  | _, ball _ φ | _, bex _ φ => φ.IsDelta0
  | _, all _ | _, ex _ => False

/-- Relativize unbounded quantifiers to the variable `z` (`A^z`), used in the
`Π_N`-reflection schema. TODO. -/
def relativize {n : ℕ} (φ : Formula n) (z : Fin n) : Formula n := sorry

end Formula

/-! ### Strict `Σₙ`/`Πₙ` classes

`Πₘ₊₁` is a block of unbounded `∀` in front of a `Σₘ` formula (dually for `Σ`).
This rigid shape is what Lemma 5.1, Case 1 needs (splitting `Γ ⊂ Πₖ₊₁(π)`).
Equivalence with the liberal classes is a KP-internal fact, postponed. -/

mutual
inductive IsSigma : ℕ → {n : ℕ} → Formula n → Prop
  | delta0 {m n : ℕ} {φ : Formula n} : φ.IsDelta0 → IsSigma m φ
  | pi {m n : ℕ} {φ : Formula n} : IsPi m φ → IsSigma (m + 1) φ
  | ex {m n : ℕ} {φ : Formula (n + 1)} : IsSigma (m + 1) φ → IsSigma (m + 1) (.ex φ)

inductive IsPi : ℕ → {n : ℕ} → Formula n → Prop
  | delta0 {m n : ℕ} {φ : Formula n} : φ.IsDelta0 → IsPi m φ
  | sigma {m n : ℕ} {φ : Formula n} : IsSigma m φ → IsPi (m + 1) φ
  | all {m n : ℕ} {φ : Formula (n + 1)} : IsPi (m + 1) φ → IsPi (m + 1) (.all φ)
end

end Arai
