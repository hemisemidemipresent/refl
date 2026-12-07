# Errata and ambiguities in arXiv:1907.07611v1

Record every deviation from the paper here, with the Lean declaration that resolves it.

| # | Location | Issue | Resolution |
|---|---|---|---|
| 1 | Def 2.5.3 vs rfl(𝕂,N,0⃗,0⃗) (Def 4.6), Lemma 5.2 | `lh(0⃗)` is `N−2` in one place, `N−1` in the others | Fix length `N−2`; `k = N` marks the 𝕂 case (`Term.psi0`, `RflSide`) |
| 2 | Lemma 3.4 vs Prop 2.19 | 3.4 has 4 ψ-clauses, 2.19 has 6 (3.4.3 uses `b ≥ a` and absorbs 2.19.4/2.19.6). Agreement is only semantic | Lemma 3.4 is the definition of `Term.lt`; re-prove needed properties from it |
| 3 | Lemma 4.11 | "a b < λ" is garbled | Read as `a ≤ b < λ`? To check against Buchholz [6] |
| 4 | Lemma 5.1 Case 2 | stray `c₁` in `H(ν⃗, κ, c₁, Θ∪{κ})` | presumably `c` |
| 5 | Remark after Def 4.6 | `H(ν⃗, π, γ, γ₀, Θ)` has an extra argument | presumably `H(ν⃗, π, γ, Θ)` |
| 6 | §4.2 | `H_γ[Θ]` used both as an operator and as the set `H_γ(Θ)` | `Arai.H N γ Θ` is the set `H_γ(Θ)` |
| 7 | Def 3.1.2c/d | Not an error, but easy to miss: `ω^β ∈ OT` only for `β > 𝕂`; below 𝕂 powers are `φ0β` | `Term.one := phi zero zero`; test `#guard !isOT N (.omega .zero)` |
