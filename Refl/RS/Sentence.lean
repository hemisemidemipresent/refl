import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Union
import Refl.Syntax.Formula
import Refl.OT.API

/-!
# The ramified language `RS` (§4.1)

**Sentences are closures** `⟨φ, env, κ⟩`: a set-theoretic formula, an assignment of RS-terms
to its free variables, and the bound `κ` that its unbounded quantifiers range over
(`L_κ`; `κ = 𝕂` for unrelativized). Consequences:

* `θ^{(λ,κ)}` replaces the `κ` field (`Sentence.restrict`);
* instances `A(b)` extend `env` by `Fin.snoc` — no substitution lemmas anywhere;
* embedding (Lemma 4.14) is "for every `env`".

The `and`/`or` glue is only needed for `(c ε a ∧ c = b)` in the unfolding of `b ∈ a`
(Def 4.3), whose two conjuncts have different environments.
-/

namespace Arai

/-- RS-terms (Def 4.1). Level constraints (`|aᵢ| < α`) are a separate predicate. -/
inductive RSTerm where
  | L (α : Term)
  /-- `[x ∈ L_α : φ^{L_α}(x, ps)]`; `x` is the last variable of `φ`. -/
  | comp (α : Term) {n : ℕ} (φ : Formula (n + 1)) (ps : List RSTerm)

namespace RSTerm

noncomputable instance : DecidableEq RSTerm := Classical.decEq _

/-- The level `|a|`. -/
def level : RSTerm → Term
  | L α => α
  | comp α _ _ => α

mutual
/-- `k(a)`: ordinal terms `α` such that `L_α` occurs in `a`. -/
def ords : RSTerm → Finset Term
  | L α => {α}
  | comp α _ ps => insert α (ordsList ps)

def ordsList : List RSTerm → Finset Term
  | [] => ∅
  | t :: ts => ords t ∪ ordsList ts
end

/-- Well-formed terms: parameters have levels `< α`, arity matches. TODO. -/
def WF : RSTerm → Prop := sorry

end RSTerm

/-- `Tm(α)`: well-formed RS-terms of level `< α`. -/
def Tm (α : Term) : Set RSTerm := {t | t.WF ∧ t.level < α}

inductive Sentence where
  | clo {n : ℕ} (φ : Formula n) (env : Fin n → RSTerm) (κ : Term)
  | and (A B : Sentence)
  | or (A B : Sentence)

namespace Sentence

noncomputable instance : DecidableEq Sentence := Classical.decEq _

def neg : Sentence → Sentence
  | clo φ env κ => clo φ.neg env κ
  | and A B => or A.neg B.neg
  | or A B => and A.neg B.neg

@[simp] theorem neg_neg (A : Sentence) : A.neg.neg = A := by
  induction A <;> simp [neg, *]

/-- `θ^{(l,κ)}`: unbounded quantifiers ranging over `L_κ` now range over `L_l`. -/
def restrict (l κ : Term) : Sentence → Sentence
  | clo φ env κ' => if κ' = κ then clo φ env l else clo φ env κ'
  | and A B => and (A.restrict l κ) (B.restrict l κ)
  | or A B => or (A.restrict l κ) (B.restrict l κ)

/-- `k(A)` -/
def ords : Sentence → Finset Term
  | clo _ env κ => insert κ (Finset.univ.biUnion fun i => (env i).ords)
  | and A B | or A B => A.ords ∪ B.ords

/-- `A ∈ Σₙ(κ)` (Def 4.2.4). -/
def IsSigmaAt (n : ℕ) (κ : Term) : Sentence → Prop
  | clo φ _ κ' => κ' = κ ∧ IsSigma n φ
  | _ => False

/-- `A ∈ Πₙ(κ)`. -/
def IsPiAt (n : ℕ) (κ : Term) : Sentence → Prop
  | clo φ _ κ' => κ' = κ ∧ IsPi n φ
  | _ => False

/-- Rank `rk(A)` (Def 4.4). TODO. -/
def rank (A : Sentence) : Term := sorry

end Sentence

/-- Finite sets of sentences. -/
abbrev Sequent := Finset Sentence

def Sequent.ords (Γ : Sequent) : Finset Term := Γ.biUnion Sentence.ords

/-! ### Characteristic `A ≃ ⋁(A_ι)_{ι∈J}` / `⋀(A_ι)_{ι∈J}` (Def 4.3)

Every lemma about derivations handles exactly one `⋁` and one `⋀` case. -/

inductive Conn | disj | conj
  deriving DecidableEq

/-- Indices: `Bool` for binary connectives, RS-terms for quantifiers and `∈`. -/
inductive Ix where
  | bool (b : Bool)
  | term (t : RSTerm)

/-- `|ι|` -/
def Ix.level : Ix → Term
  | .bool _ => .zero
  | .term t => t.level

/-- `k(ι)` -/
def Ix.ords : Ix → Finset Term
  | .bool _ => ∅
  | .term t => t.ords

structure Char where
  conn : Conn
  J : Set Ix
  inst : Ix → Sentence

/-- The characteristic of a sentence. TODO (Def 4.3). -/
def Sentence.char (A : Sentence) : Char := sorry

theorem Sentence.char_neg (A : Sentence) :
    A.neg.char.J = A.char.J ∧ A.neg.char.conn ≠ A.char.conn ∧
      ∀ ι, A.neg.char.inst ι = (A.char.inst ι).neg := sorry

/-- Prop 4.5.3: `rk(A_ι) < rk(A)`. -/
theorem Sentence.rank_inst_lt (A : Sentence) {ι : Ix} (h : ι ∈ A.char.J) :
    (A.char.inst ι).rank < A.rank := sorry

end Arai
