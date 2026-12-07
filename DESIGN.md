# Formalizing Arai, *A simplified ordinal analysis of first-order reflection* (arXiv:1907.07611)

Toolchain: Lean `v4.36.0`, mathlib `v4.36.0` (pinned in `lean-toolchain` / `lakefile.toml`).
Build: `lake exe cache get && lake build`.

## Two facts that shape everything

1. **§2 cannot be formalized in Lean.** It works in ZF + V=L + a Π¹_{N−2}-indescribable cardinal
   (weakly compact for N=3), beyond the consistency strength of Lean's type theory. So the
   paper's semantic justification of `OT` (Lemma 3.4, Prop. 2.19) is unavailable.
2. **Well-foundedness of `OT` is used inside cut elimination**, not just at the end:
   Lemma 5.2 has main induction on `π ∈ OT` (IH applied to `κ, ρ, τ⁺, ρ⁺`, not subterms), and
   Lemmas 5.1/5.2 apply the IH to derivations produced by Inversion (not subderivations).

## 1. Encoding the theory

| Decision | Where |
|---|---|
| Own minimal syntax, NNF, well-scoped `Formula n`, **de Bruijn levels**, bounded quantifiers primitive, `=` defined | `Refl/Syntax/Formula.lean` |
| Strict Σₙ/Πₙ classes (Πₘ₊₁ = ∀-block over Σₘ) — what Lemma 5.1 Case 1 needs | same |
| `KPΠ_N` as an inductive predicate on sentences (universal closures) | `Refl/KP/Axioms.lean` |
| Finitary Tait calculus on sequents in a common context; ∀-rules weaken, no eigenvariables | `Refl/KP/Calculus.lean` |
| **RS sentences are closures** `⟨φ, env, κ⟩`: `θ^{(λ,κ)}` = field update, `A(b)` = `Fin.snoc env b`, embedding = "∀ env" | `Refl/RS/Sentence.lean` |
| Connectives only via `char : Sentence → ⋁/⋀ × J × inst` (Def 4.3) | same |
| Final theorem stated syntactically (cut-free derivation of `θ^{(α,Ω)}`); `L_α ⊨ θ` is an optional later layer | `Refl/CutElim/Main.lean` |

**Open:** how `θ^{L_Ω}` is expressed in KP's language (`Formula.relOmega`) and how the embedding
maps it to `clo φ _ Ω`.

## 2. `OT` vs mathlib's `Ordinal`

* One raw `Term` inductive for `OT` and `E` (`Refl/OT/Term.lean`). Sequences ν⃗ are stored with
  `nil`/`cons` constructors because `deriving DecidableEq` rejects nested `List`; use
  `Term.psiL`/`toList` to work with `List Term`.
* `Term.lt`, `Term.Kδ`, `Term.isOT`: to be written as **one** function, terminating on size (ℓα).
  Lemma 3.4's clauses **are** the definition of `<`.
* Transitivity/trichotomy are proved syntactically (`OT.lt_trans'`, …), never assumed:
  a false assumption about a concrete definition would make everything vacuous.
  Test `<` with `#eval`/Plausible before proving.
* `Hull` is an inductive predicate (operator laws free); `Hull.hull_iff_Kδ` = Prop 3.3.
* **The only non-finitary hypothesis:** `[OTWellFounded N]`. Discharge later via Arai's syntactic
  well-foundedness proof (ref. [5]).
* `Ordinal` never appears in the notation layer. Don't `open Ordinal` (notation clashes).
* Downstream code should only need `Refl/OT/API.lean`.

## 3. Case explosion

* `Deriv` has **one constructor**: every rule has premises `Γ ∪ Δᵢ` under control `Θ ∪ Θᵢ` at
  heights `aᵢ < a`; legality is `RuleOK` (`Refl/Deriv/Basic.lean`). Structural lemmas are
  proved once.
* TODO `Deriv.transport`: generic lifting for pass-through cases (5.1 Cases 3, 5, 7, 8, others;
  5.2 Case 5.1). State it after writing the first two such cases by hand.
* Side conditions dominate: tag monotonicity of `#`, `ω^·`, `ψ` with `@[gcongr]`, make the
  `Hull` constructors an Aesop rule set, compare natural sums as multisets of components.
* One Lean lemma per paper case; the main inductions only dispatch.
* Sequence indices 2…N−1: `Idx N` / `Term.m k`; never shift by hand.

## Layout

```
paper/                       transcription of the paper, one file per section
scripts/check.sh             build + forbidden constructs + frozen statements + axioms + tests
scripts/Signatures.lean      frozen statements (baseline: scripts/signatures.expected)
ReflTest/                    #guard cases and Plausible properties for Term.lt
Refl/Syntax/Formula.lean     formulas, neg, rename, Σₙ/Πₙ
Refl/KP/{Axioms,Calculus}    KPΠ_N and its finitary calculus
Refl/OT/Term                 raw terms
Refl/OT/Order                <, K_δ, OT, LinearOrder, OTWellFounded
Refl/OT/Seq                  ≤pt, <sd, ≤sp, <lx, SD (Def 2.1, 2.15–2.20)
Refl/OT/Hull                 H_γ(X)
Refl/OT/API                  interface used by §§4–5
Refl/RS/Sentence             RS-terms, sentences, char, rank
Refl/Deriv/{Basic,Lemmas}    Def 4.6, Lemmas 4.7–4.12
Refl/CutElim/Embedding       Lemmas 4.13–4.14
Refl/CutElim/Lowering        Lemma 5.1
Refl/CutElim/Collapsing      Lemma 5.2
Refl/CutElim/Main            Theorem 1.1
```

## Suggested order of work

1. `Term.lt`/`Kδ`/`isOT` + `#eval` tests → order theorems (finite combinatorics, biggest risk).
2. `Sentence.char`, `rank`; Lemmas 4.7–4.12.
3. Embedding.
4. Lemma 5.1, then 5.2, then Theorem 1.1.
