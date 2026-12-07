# Formalizing Arai's ordinal analysis of Π_N-reflection in Lean 4

Paper: arXiv:1907.07611. Design: `DESIGN.md`. Paper deviations: `ERRATA.md`.

## Reading the paper

**Do not open `paper/Arai.pdf`.** Use the transcription in `paper/` (one file per section; every
numbered item is a heading):

```
grep -n "Definition 3.1" paper/*.md       # find an item
```

Then read only that part of the file. If the transcription looks wrong or is marked **[?]**,
say so rather than guessing; the user checks against the PDF.

## Build and check

Lean is installed via elan (`~/.elan/bin`; add it to `PATH` if `lake` is not found).

| Command | Use |
|---|---|
| `lake env lean Refl/Path/File.lean` | fast check of one file (after its imports are built) |
| `lake build` | build everything |
| `scripts/check.sh` | **run before declaring any task done**: build, forbidden constructs, frozen statements, axioms, tests, sorry count |

Never run `lake update` or change `lean-toolchain`/the mathlib pin without being asked.

## Hard rules

1. **Frozen statements.** Never change a type listed in `scripts/Signatures.lean` (theorem
   statements, `Deriv`, `RuleOK`, `Hull`, `Term`, `Formula`, …) without the user's explicit
   approval. `scripts/check.sh` fails on any change. After approval:
   `scripts/check.sh --update-signatures` and commit the new `scripts/signatures.expected`
   together with the change. Do not weaken a hypothesis or strengthen a conclusion to make a
   proof go through: stop and report instead.
2. **No escape hatches.** No `axiom`, `native_decide`, `implemented_by`, `@[extern]`,
   `unsafe`, `set_option maxHeartbeats 0`. The only non-finitary assumption is the
   `[OTWellFounded N]` hypothesis; never add another one.
3. **Never assume properties of a concrete definition.** If a proof needs "`Term.lt` is
   transitive", prove it or leave a `sorry` in that lemma, never add it as a hypothesis.
4. **Filling a `sorry` *definition* body** (e.g. `Term.lt`, `Ax.pair`, `resolvent`) changes the
   meaning of frozen statements that mention it. Follow the paper exactly; any deviation goes in
   `ERRATA.md` with the Lean name that resolves it.
5. **Cite the paper.** Every definition/lemma docstring names its paper item
   ("Def 3.1.2h", "Lemma 5.1, Case 4").
6. **One Lean lemma per paper case** in `Refl/CutElim/`; the main induction only dispatches.
7. `Ordinal` (mathlib) must not appear in `Refl/OT`, `Refl/RS`, `Refl/Deriv`, `Refl/CutElim`.
   Don't `open Ordinal` (its `ω`/`♯` notation clashes).

## Conventions

- Namespace `Arai`. Raw ordinal terms are `Arai.Term`; `OT N` is the subtype.
- In OT, `ω^β` is only for `β > 𝕂`; small powers are Veblen terms (`1 = φ00 = Term.one`,
  `ω = φ01`). See Def 3.1.2c/d.
- Sequences ν⃗ = (ν₂,…,ν_{N−1}) are `List Term` of length `N − 2`; entry `k` is
  `ν.getD (k - 2) 0`. Inside `Term.psi` they are stored with `nil`/`cons`; build with `psiL`.
- Formulas use de Bruijn **levels** (the bound variable is `Fin.last n`).
- RS sentences are closures `Sentence.clo φ env κ`; `θ^{(λ,κ)}` is `Sentence.restrict`.
- Ordinal side conditions: prefer reusable `@[gcongr]`/`@[simp]` lemmas over ad-hoc proofs.

## Tests

`ReflTest/OTCases.lean` (hand-checked `#guard`s with paper citations) and
`ReflTest/Properties.lean` (Plausible). They are skipped by `check.sh` until `Term.lt` is
implemented. Add a case for every bug fixed in `lt`/`isOT`.

## Worktrees (parallel agents)

Each worktree needs its own `.lake`. Either:
- `lake exe cache get` in the worktree (mathlib's cache is shared in the user cache dir, but
  the package clones are not, so this re-clones dependencies), or
- reuse the main checkout's packages with a directory junction (Windows):
  `cmd /c mklink /J <worktree>\.lake\packages <main>\.lake\packages`
  (only while both use the same `lake-manifest.json`).

Work on disjoint files; never edit `scripts/signatures.expected` from a worktree.
