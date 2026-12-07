# Arai, *A simplified ordinal analysis of first-order reflection*

arXiv:1907.07611v1 (12 Jul 2019). Toshiyasu Arai.

Markdown/LaTeX transcription of the paper, split by section so that a single
definition or lemma can be found with `grep` (every numbered item is a heading,
e.g. `grep -n "Definition 3.1" paper/*.md`).

> **Transcribed by an AI agent from PDF text extraction.** Sub/superscripts were
> reconstructed by hand. Places where the extraction was ambiguous are marked **[?]**.
> If something matters for a Lean statement, check it against the PDF (`Arai.pdf`,
> not tracked). Corrections to the *paper itself* go in `ERRATA.md`, not here;
> corrections to the *transcription* go here.

| File | Contents |
|---|---|
| `01-introduction.md` | §1: Πₙ-reflection, Theorems 1.1–1.3 |
| `02-ordinals.md` | §2: Def 2.1–Prop 2.21 (set-theoretic ordinals, Mahlo classes, irreducible sequences, SD) |
| `03-notation-system.md` | §3: Def 3.1, Prop 3.2–3.5, Lemma 3.4 (the computable system OT) |
| `04-derivations.md` | §4: RS, Def 4.1–4.6, Lemmas 4.7–4.14 |
| `05-cut-elimination.md` | §5: Lemmas 5.1, 5.2, proof of Theorem 1.1 |

## Notation conventions used in the transcription

| Paper | Here |
|---|---|
| blackboard K | $\mathbb{K}$ |
| calligraphic H | $\mathcal{H}_a(X)$ |
| $Mh^a_k(\xi)$ | `Mh^a_k(\xi)` |
| $\psi^{\vec\xi}_\pi(a)$ | `\psi^{\vec\xi}_\pi(a)` |
| $\vdash^a_b$ | `\vdash^a_b` (height $a$, cut rank $< b$) |
| $\theta^{(\lambda,\kappa)}$ | replace $L_\kappa$ by $L_\lambda$ in unbounded quantifiers |
| $\#$ | natural (commutative) sum |

Throughout, $N \ge 3$ is fixed; $\Lambda = \varepsilon_{\mathbb{K}+1}$; $\varepsilon(\Lambda) = \varepsilon_{\mathbb{K}+2}$.

Variable conventions (§2, and §§4–5 for terms): $a,b,c,\alpha,\beta,\gamma,\dots < \Lambda$;
$\xi,\zeta,\nu,\mu,\iota,\dots < \varepsilon(\Lambda)$; $\vec\xi,\vec\nu,\dots$ finite sequences of those;
$\pi,\kappa,\rho,\sigma,\tau,\lambda$ regular ordinals (in §§4–5: regular ordinal terms).

## References of the paper

1. T. Arai, Iterating the recursively Mahlo operations, Proc. 13th ICLMPS (2009) 21–35.
2. T. Arai, Wellfoundedness proofs by means of non-monotonic inductive definitions II: first order operators, APAL 162 (2010) 107–143.
3. T. Arai, Conservations of first-order reflections, JSL 79 (2014) 814–825.
4. T. Arai, Proof theory for theories of ordinals III: Π_N-reflection, in *Gentzen's centenary*, Springer 2015, 357–424.
5. T. Arai, Wellfoundedness proof for first-order reflection, draft, arXiv.
6. W. Buchholz, A simplified version of local predicativity, in *Proof Theory*, CUP 1992, 115–147.
7. W. Pohlers, J.-C. Stegert, Provable recursive functions of reflection, in *Logic, Construction, Computation*, 2012, 381–474.
8. M. Rathjen, Proof theory of reflection, APAL 68 (1994) 181–224.
9. M. Rathjen, An ordinal analysis of stability, AML 44 (2005) 1–62.
