import Mathlib.Data.List.Basic

/-!
# Raw ordinal terms

One untyped syntax for both `OT` (ordinals `< Λ = ε_{𝕂+1}`) and `E` (ordinals `< ε(Λ)`,
Cantor normal form base `Λ`), over the symbols `{0, 𝕂, Λ, +, ω, φ, Ω, ψ}` (§3).
Well-formedness lives in `Bool` predicates (`Refl.OT.Order`), not in the type,
so `DecidableEq` is derivable and recursion is plain structural recursion.

Sequences `ν⃗ = (ν₂, …, ν_{N-1})` are `List Term` of length `N - 2`; component `k`
is `ν.getD (k - 2) 0` (`Seq.get`). **Mathlib's `Ordinal` is never used in this layer.**
-/

namespace Arai

inductive Term where
  | zero
  /-- `𝕂`, the least `Π_N`-reflecting ordinal. -/
  | K
  /-- `a + b`; normal form is right-nested sums of additive principal terms, decreasing. -/
  | add (a b : Term)
  /-- `ω^a` -/
  | omega (a : Term)
  /-- binary Veblen `φ a b` (`a, b < 𝕂`) -/
  | phi (a b : Term)
  /-- `Ω_a` -/
  | Omega (a : Term)
  /-- `ψ^ν⃗_π(a)`; `nu` is a sequence built from `nil`/`cons` (use `Term.psiL`). -/
  | psi (nu pi a : Term)
  /-- E-terms: `Λ^ξ · b + rest` (Def 3.1.1c, built right-nested, exponents decreasing). -/
  | lam (xi b rest : Term)
  /-- Sequences `ν⃗` stored inside terms (avoids a nested `List`, which `deriving` rejects). -/
  | nil
  | cons (x xs : Term)
  deriving DecidableEq, Repr, Inhabited

namespace Term

instance : Zero Term := ⟨zero⟩

def ofList : List Term → Term
  | [] => nil
  | x :: xs => cons x (ofList xs)

def toList : Term → List Term
  | cons x xs => x :: toList xs
  | _ => []

@[simp] theorem toList_ofList (l : List Term) : toList (ofList l) = l := by
  induction l <;> simp [ofList, toList, *]

/-- `ψ^ν⃗_π(a)` from a list `ν⃗`. -/
abbrev psiL (ν : List Term) (π a : Term) : Term := psi (ofList ν) π a

/-- `1 = φ00`. Not `omega zero`: by Def 3.1.2d, `ω^β ∈ OT` only for `β > 𝕂`;
smaller powers are Veblen terms (`ω^β = φ0β`). -/
def one : Term := phi zero zero

/-- `Ω = Ω₁ = ω₁^CK` -/
def Om : Term := Omega one

/-- `ω_n(x)`: `ω_0(x) = x`, `ω_{n+1}(x) = ω^{ω_n(x)}`. -/
def omegaTower : ℕ → Term → Term
  | 0, x => x
  | n + 1, x => omega (omegaTower n x)

/-- `ψ^{0⃗}_π(a)` with `lh(0⃗) = N - 2`. -/
def psi0 (N : ℕ) (π a : Term) : Term := psiL (List.replicate (N - 2) zero) π a

/-- Successor test on normal forms (last summand is `1`). -/
def isSucc : Term → Bool
  | add _ b => b == one || b.isSucc
  | t => t == one

/-- Regular terms: `𝕂`, `Ω_{β+1}`, `ψ^ν⃗_π(a)` with `ν⃗ ≠ 0⃗` (§3). -/
def isRegular : Term → Bool
  | K => true
  | Omega β => β.isSucc
  | psi ν _ _ => ν.toList.any (· != zero)
  | _ => false

/-- Mahlo terms: `𝕂` and `ψ^ν⃗_π(a)` with `ν⃗ ≠ 0⃗`. -/
def isMahlo : Term → Bool
  | K => true
  | psi ν _ _ => ν.toList.any (· != zero)
  | _ => false

/-- Components `K(ξ)` of an E-term (Def 2.1.1 / 3.1.1). -/
def comps : Term → List Term
  | zero => []
  | lam xi b rest => b :: (comps xi ++ comps rest)
  | t => [t]

/-- `K(ν⃗) = ⋃ K(νᵢ)` -/
def compsSeq (ν : List Term) : List Term := ν.flatMap comps

/-- `m_k(α)`: the `k`-th entry of the sequence of a Mahlo term (`2 ≤ k ≤ N-1`). -/
def m (k : ℕ) : Term → Term
  | psi ν _ _ => ν.toList.getD (k - 2) zero
  | _ => zero

/-- `pd(ψ^ν⃗_π(a)) = π` -/
def pd : Term → Option Term
  | psi _ π _ => some π
  | _ => none

end Term

/-- Index set `{k | 2 ≤ k < N}` for sequence entries; avoids off-by-one shifts. -/
abbrev Idx (N : ℕ) := {k : ℕ // 2 ≤ k ∧ k < N}

end Arai
