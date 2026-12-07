import Refl.RS.Sentence

/-!
# Operator controlled derivations (Def 4.6)

`Deriv N γ Θ a b Γ` is `(H_γ, Θ) ⊢^a_b Γ`.

**One generic rule shape.** All five rules (`⋁`, `⋀`, cut, `Ω ∈ M₂`, `rfl`) have premises
`Γ ∪ Δᵢ` under control `Θ ∪ Θᵢ` at heights `aᵢ < a`. So `Deriv` has a single constructor
taking an `Inf` (the premise family) and a proof `RuleOK` that it is a legal instance.
Structural lemmas are then proved once, and pass-through cases of the cut-elimination
lemmas go through `Deriv.transport` (`Refl.Deriv.Lemmas`).
-/

namespace Arai

open Term

/-- The premise family of an inference. -/
structure Inf where
  I : Type
  Δ : I → Sequent
  Θ' : I → Finset Term
  ht : I → Term

/-- `C(π, γ, Θ)` (9). -/
def clubC (N : ℕ) (π γ : Term) (Θ : Finset Term) : Set Term :=
  {ρ | ρ < π ∧ (∀ x, Hull N γ {β | β < ρ} x → x < π → x < ρ) ∧ ∀ θ ∈ Θ, θ < π → θ < ρ}

/-- Resolvent class `H(ν⃗, π, γ, Θ)` (Def 4.6, rfl.3). -/
def resolvent (N : ℕ) (ν : List Term) (π γ : Term) (Θ : Finset Term) : Set Term :=
  {ρ | ρ.isRegular ∧ ρ ∈ clubC N π γ Θ ∧
    ∀ i, 2 ≤ i → i < N → leSp (ν.getD (i - 2) .zero) (ρ.m i) ∧
      ∀ c ∈ comps (ρ.m i), Hull N (maxL (comps (ρ.m i))) {β | β < ρ} c}
where
  /-- `max K(μ)`. TODO: needs `LinearOrder`-style max on terms. -/
  maxL (_ : List Term) : Term := sorry

/-- Side conditions of `rfl(π, k, ξ⃗, ν⃗)` other than the premises: (7), (8), `π` Mahlo,
`π ∈ H_γ[Θ] ∩ (b+1)`, the `π = 𝕂` normalization. TODO. -/
def RflSide (N : ℕ) (γ : Term) (Θ : Finset Term) (b π : Term) (k : ℕ)
    (ξ ν : List Term) : Prop := sorry

variable (N : ℕ) (γ : Term)

inductive RuleOK (Θ : Finset Term) (a b : Term) (Γ : Sequent) : Inf → Prop
  | disj {A : Sentence} {ι : Ix} (a₀ : Term) :
      A ∈ Γ → A.char.conn = .disj → ι ∈ A.char.J → ι.level < a →
      RuleOK Θ a b Γ ⟨Unit, fun _ => {A.char.inst ι}, fun _ => ∅, fun _ => a₀⟩
  | conj {A : Sentence} (ht : A.char.J → Term) :
      A ∈ Γ → A.char.conn = .conj →
      RuleOK Θ a b Γ ⟨A.char.J, fun ι => {A.char.inst ι}, fun ι => ι.1.ords, ht⟩
  | cut (C : Sentence) (a₀ : Term) : C.rank < b →
      RuleOK Θ a b Γ ⟨Bool, fun x => if x then {C} else {C.neg}, fun _ => ∅, fun _ => a₀⟩
  /-- `(Ω ∈ M₂)`: premises `Γ, C` and `¬C^{(α,Ω)}, Γ` (control `+ωα`) for `α < Ω`. -/
  | omegaM2 (C : Sentence) (aℓ : Term) (ar : Term → Term) : C.IsPiAt 2 Om → Om ≤ b →
      RuleOK Θ a b Γ ⟨Option {α : Term // α < Om},
        fun | none => {C} | some α => {(C.restrict α.1 Om).neg},
        fun | none => ∅ | some α => {.omega α.1},
        fun | none => aℓ | some α => ar α.1⟩
  /-- `rfl(π, k, ξ⃗, ν⃗)`: premises `Γ, ¬δ` (δ ∈ Δ) and `Γ, Δ^{(ρ,π)}` (control `+ρ`)
  for `ρ` in the resolvent class; heights bounded by `a₀ ∈ H_γ[Θ] ∩ a` (10). -/
  | rfl (π : Term) (k : ℕ) (ξ ν : List Term) (Δ : Sequent) (aℓ a₀ : Term)
      (ar : Term → Term) :
      RflSide N γ Θ b π k ξ ν → (∀ δ ∈ Δ, δ.IsSigmaAt k π) →
      aℓ ≤ a₀ → (∀ ρ ∈ resolvent N ν π γ Θ, ar ρ ≤ a₀) → a₀ ∈ H N γ Θ → a₀ < a →
      RuleOK Θ a b Γ ⟨{δ // δ ∈ Δ} ⊕ resolvent N ν π γ Θ,
        fun | .inl δ => {δ.1.neg} | .inr ρ => Δ.image (Sentence.restrict ρ.1 π),
        fun | .inl _ => ∅ | .inr ρ => {ρ.1},
        fun | .inl _ => aℓ | .inr ρ => ar ρ.1⟩

/-- `(H_γ, Θ) ⊢^a_b Γ` -/
inductive Deriv : Finset Term → Term → Term → Sequent → Prop
  | mk {Θ : Finset Term} {a b : Term} {Γ : Sequent} (r : Inf) :
      (∀ x ∈ insert a Γ.ords, x ∈ H N γ Θ) →
      RuleOK N γ Θ a b Γ r →
      (∀ i, r.ht i < a) →
      (∀ i, Deriv (Θ ∪ r.Θ' i) (r.ht i) b (Γ ∪ r.Δ i)) →
      Deriv Θ a b Γ

end Arai
