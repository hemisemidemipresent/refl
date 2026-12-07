# §1 Introduction

Let $ORD$ denote the class of all ordinals, $A \subset ORD$ and $\alpha$ a limit ordinal.
$\alpha$ is said to be **$\Pi_n$-reflecting on $A$** iff for any $\Pi_n$-formula $\varphi(x)$ and any
$b \in L_\alpha$, if $\langle L_\alpha, \in\rangle \models \varphi(b)$, then there exists a
$\beta \in A \cap \alpha$ such that $b \in L_\beta$ and $\langle L_\beta, \in\rangle \models \varphi(b)$.
Write $\alpha \in rM_n(A) :\Leftrightarrow \alpha$ is $\Pi_n$-reflecting on $A$. $\alpha$ is
**$\Pi_n$-reflecting** iff $\alpha$ is $\Pi_n$-reflecting on $ORD$.

It is not hard to show that the assumption that the universe is $\Pi_n$-reflecting is
proof-theoretically reducible to iterabilities of the lower operation $rM_{n-1}$ (and Mostowski
collapsings), cf. [3].

In this paper we aim at an ordinal analysis of $\Pi_n$-reflection. Such an analysis was done by
Pohlers and Stegert [7] using reflection configurations introduced in Rathjen [9], and an
alternative analysis in [1, 2, 4] with the complicated combinatorial arguments of ordinal
diagrams and finite proof figures. Our approach is simpler in view of combinatorial arguments.
In [1], a $\Pi_n$-reflecting universe is resolved in ramified hierarchies of lower Mahlo
operations, and ultimately in iterations of recursively Mahlo operations. Our ramification
process is akin to a tower, i.e., has an exponential structure. It is natural that an exponential
structure emerges in lowering and eliminating first-order formulas (in reflections), cf. ordinal
analysis for the fragments $I\Sigma_{n-3}$ of first-order arithmetic. Mahlo classes $Mh_k(\xi)$
defined in Definition 2.5 to resolve or approximate $\Pi_n$-reflection are based on similar
structure. As in Rathjen's analysis for $\Pi_3$-reflection in [8], thinning operations are applied
on the Mahlo classes $Mh_k(\xi)$, and this yields an exponential structure similar to the one in
[1] as follows.

Consider the simplest case $N = 4$. Let $\Lambda := \varepsilon_{\mathbb{K}+1}$, the next epsilon
number above the least $\Pi_4$-reflecting ordinal $\mathbb{K}$. Roughly $\pi \in Mh_3(\xi)$
designates the fact that an ordinal $\pi$ is $\Pi_3$-reflecting on $Mh_3(\nu)$ for any
$\nu < \xi < \Lambda$. Suppose a $\Pi_3$-sentence $\theta$ on $L_\pi$ is derived from the
assumption $\pi \in Mh_3(\xi)$. We need to find an ordinal $\kappa < \pi$ for which
$L_\kappa \models \theta$ holds. It turns out that $\kappa \in Mh_2(\Lambda^\xi a)$ suffices for
an ordinal $a < \Lambda$, where the ordinal $\kappa$ in the class $Mh_2(\Lambda^\xi a)$ is
$\Pi_2$-reflecting on classes $Mh_2(\Lambda^\xi b) \cap Mh_3(\nu)$ for any $b < a$ and any
$\nu < \xi$. Note that the class $Mh_2(\Lambda^\xi a)$ is not obtained through iterations of
recursively Mahlo operations since it involves $\Pi_4$-definable classes $Mh_3(\nu)$. The classes
$Mh_3(\nu)$ $(\nu < \xi)$ for the assumption $\pi \in Mh_3(\xi)$ are thinned out with the new
classes $Mh_2(\Lambda^\xi b)$ $(b < \Lambda)$, cf. Lemma 5.1.

Let $\mathsf{KP\Pi}_N$ denote the set theory for $\Pi_N$-reflecting universes, and $\mathsf{KP}\omega$
Kripke–Platek set theory with the axiom of infinity. $OT$ is a computable notation system of
ordinals defined in §3, $\Omega = \omega_1^{CK}$ and $\psi_\Omega$ is a collapsing function such
that $\psi_\Omega(\alpha) < \Omega$. $\mathbb{K}$ is an ordinal term denoting the least
$\Pi_N$-reflecting ordinal in the theorems.

## Theorem 1.1

Suppose $\mathsf{KP\Pi}_N \vdash \theta$ for a $\Sigma_1(\Omega)$-sentence $\theta$. Then we can find
an $n < \omega$ such that for $\alpha = \psi_\Omega(\omega_n(\mathbb{K}+1))$, $L_\alpha \models \theta$.

Actually the bound is seen to be tight, cf. [5].

## Theorem 1.2

$\mathsf{KP\Pi}_N$ proves that each initial segment
$\{\alpha \in OT : \alpha < \psi_\Omega(\omega_n(\mathbb{K}+1))\}$ $(n = 1, 2, \dots)$ is well-founded.

Thus the ordinal $\psi_\Omega(\varepsilon_{\mathbb{K}+1})$ is seen to be the proof-theoretic ordinal
of $\mathsf{KP\Pi}_N$.

## Theorem 1.3

$$\psi_\Omega(\varepsilon_{\mathbb{K}+1}) = |\mathsf{KP\Pi}_N|_{\Sigma^\Omega_1}
:= \min\{\alpha \le \omega_1^{CK} : \forall \theta \in \Sigma_1(\mathsf{KP\Pi}_N \vdash \theta^{L_\Omega}
\Rightarrow L_\alpha \models \theta)\}.$$

$A \subset ORD$ is **$\Pi^1_n$-indescribable in $\alpha$** iff for any $\Pi^1_n$-formula
$\varphi(X)$ and any $B \subset ORD$, if $\langle L_\alpha, \in; B\cap\alpha\rangle \models
\varphi(B\cap\alpha)$, then there exists a $\beta \in A \cap \alpha$ such that
$\langle L_\beta, \in; B\cap\beta\rangle \models \varphi(B\cap\beta)$. A regular cardinal $\pi$ is
$\Pi^1_n$-indescribable iff $ORD$ is $\Pi^1_n$-indescribable in $\pi$.

## Contents of the paper

In §2 we define simultaneously iterated Skolem hulls $\mathcal{H}_\alpha(X)$ of sets $X$ of
ordinals, ordinals $\psi^{\vec\xi}_\kappa(\alpha)$ for regular cardinals $\kappa$,
$\alpha < \varepsilon_{\mathbb{K}+1}$ and sequences $\vec\xi = (\xi_2, \dots, \xi_{N-1})$ of
ordinals $\xi_i < \varepsilon_{\mathbb{K}+2}$, and classes $Mh^\alpha_k(\xi)$ *under the
assumption* that a $\Pi^1_{N-2}$-indescribable cardinal $\mathbb{K}$ exists. It is shown that for
$2 \le k < N$, $\alpha < \varepsilon_{\mathbb{K}+1}$ and each $\xi < \varepsilon_{\mathbb{K}+2}$,
($\mathbb{K}$ is a $\Pi^1_{N-2}$-indescribable cardinal) $\to \mathbb{K} \in Mh^\alpha_k(\xi)$ in
$\mathsf{ZF} + (V = L)$.

In §3 a computable notation system $OT$ of ordinals is extracted. Following Buchholz [6],
operator controlled derivations for $\mathsf{KP\Pi}_N$ are introduced in §4, and inference rules for
$\Pi_N$-reflection are eliminated from derivations in §5. This completes a proof of Theorem 1.1
for an upper bound.

IH denotes the Induction Hypothesis, MIH the Main IH and SIH the Subsidiary IH. We are assuming
tacitly the axiom of constructibility $V = L$. Throughout this paper $N \ge 3$ is a fixed integer.
