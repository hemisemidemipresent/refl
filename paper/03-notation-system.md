# §3 Computable notation system $OT$

> Formalized in `Refl/OT/`. **Lemma 3.4's clauses are the definition of `Term.lt`.**

In this section (except Proposition 3.3) we work in a weak fragment of arithmetic, e.g. in the
fragment $I\Sigma_1$ or even in the bounded arithmetic $S^1_2$. Referring to Proposition 2.19 the sets of
ordinal terms $OT \subset \Lambda = \varepsilon_{\mathbb{K}+1}$ and $E \subset \varepsilon(\Lambda) = \varepsilon_{\mathbb{K}+2}$
over symbols $\{0, \mathbb{K}, \Lambda, +, \omega, \varphi, \Omega, \psi\}$ are defined recursively. $OT$ is
isomorphic to a subset of $\mathcal{H}_\Lambda(0)$. Simultaneously we define finite sets
$K_\delta(\alpha) \subset OT$ for $\delta, \alpha \in OT$, and sequences $(m_k(\alpha))_{2 \le k \le N-1}$ for
$\alpha \in OT \cap \mathbb{K}$, where in $\alpha = \psi^{\vec\nu}_\pi(a)$, $m_k(\alpha) = \nu_k$, i.e.,
$\vec\nu = (\nu_2, \dots, \nu_{N-1}) = (m_2(\alpha), \dots, m_{N-1}(\alpha)) = (m_k(\alpha))_k = \vec m(\alpha)$.
For $\{\alpha_0, \dots, \alpha_m, \beta\} \subset OT$,
$K_\delta(\alpha_0, \dots, \alpha_m) := \bigcup_{i \le m} K_\delta(\alpha_i)$,
$K_\delta(\alpha_0, \dots, \alpha_m) < \beta :\Leftrightarrow \forall \gamma \in K_\delta(\alpha_0, \dots, \alpha_m)\,(\gamma < \beta)$, and
$\beta \le K_\delta(\alpha_0, \dots, \alpha_m) :\Leftrightarrow \exists \gamma \in K_\delta(\alpha_0, \dots, \alpha_m)\,(\beta \le \gamma)$.

An ordinal term in $OT$ is said to be a **regular term** if it is one of the form $\mathbb{K}$,
$\Omega_{\beta+1}$ or $\psi^{\vec\nu}_\pi(a)$ with non-zero sequence $\vec\nu \ne \vec 0$. $\mathbb{K}$ and the
latter terms $\psi^{\vec\nu}_\pi(a)$ are **Mahlo terms**.

$\alpha =_{NF} \alpha_m + \cdots + \alpha_0$ means that $\alpha = \alpha_m + \cdots + \alpha_0$ and
$\alpha_m \ge \cdots \ge \alpha_0$ and each $\alpha_i$ is a non-zero additive principal number.
$\alpha =_{NF} \varphi\beta\gamma$ means that $\alpha = \varphi\beta\gamma$ and $\beta, \gamma < \alpha$.
$\alpha =_{NF} \omega^\beta$ means that $\alpha = \omega^\beta > \beta$.
$\alpha =_{NF} \Omega_\beta$ means that $\alpha = \Omega_\beta > \beta$.

Let $pd(\psi^{\vec\nu}_\pi(a)) = \pi$ (even if $\vec\nu = \vec 0$). Moreover $pd^{(n)}(\alpha)$ is defined
recursively by $pd^{(0)}(\alpha) = \alpha$ and $pd^{(n+1)}(\alpha) \simeq pd(pd^{(n)}(\alpha))$.

For terms $\pi, \kappa \in OT$, $\pi \prec \kappa$ denotes the transitive closure of the relation
$\{(\pi, \kappa) : \exists \vec\xi\,\exists b\,[\pi = \psi^{\vec\xi}_\kappa(b)]\}$, and its reflexive closure
$\pi \preceq \kappa :\Leftrightarrow \pi \prec \kappa \vee \pi = \kappa \Leftrightarrow \exists n\,(\kappa = pd^{(n)}(\pi))$.

For each ordinal term $\alpha = \psi^{\vec\nu}_\pi(a)$, a series $(\pi_i)_{i \le L}$ of ordinal terms is
uniquely determined as follows: $\pi_L = \alpha$, $\pi_i = pd(\pi_{i+1})$ and $\pi_0 = \mathbb{K}$. Call
$(\pi_i)_{i \le L}$ the **collapsing series** of $\alpha = \pi_L$.

Then an ordinal term $\alpha = \psi^{\vec\nu}_\pi(a)$ with $\vec\nu \ne \vec 0$ is constructed by
Definition 3.1.2g below iff $L = 1$. $\alpha$ is constructed by Definition 3.1.2i iff
$L \equiv 1 \pmod{N - 2}$. Otherwise $\alpha$ is constructed by Definition 3.1.2h.

## Definition 3.1

$\ell\alpha$ denotes the number of occurrences of symbols $\{0, \mathbb{K}, \Lambda, +, \omega, \varphi, \Omega, \psi\}$
in terms $\alpha \in OT \cup E$.

1. (The set $E$.)
   - (a) $0 \in E$.
   - (b) If $0 < a \in OT$, then $a \in E$. $K(a) = \{a\}$.
   - (c) If $\{\xi_i : i \le m\} \subset E$, $\xi_m > \cdots > \xi_0 > 0$ and $0 < b_i \in OT$, then
     $\sum_{i \le m} \Lambda^{\xi_i} b_i = \Lambda^{\xi_m} b_m + \cdots + \Lambda^{\xi_0} b_0 \in E$.
     $K(\sum_{i \le m} \Lambda^{\xi_i} b_i) = \{b_i : i \le m\} \cup \bigcup\{K(\xi_i) : i \le m\}$.
     (**[?]** the extraction shows "$\xi_0 > 0$"; compare (b), where exponent-0 summands are elements
     of $OT$.)
   - (d) For sequences $\vec\nu = (\nu_2, \dots, \nu_{N-1})$, let $K(\vec\nu) = \bigcup_{2 \le i \le N-1} K(\nu_i)$.

2. (The set $OT$.)
   - (a) $0, \mathbb{K} \in OT$. $m_k(0) = 0$ for any $k$, and $K_\delta(0) = K_\delta(\mathbb{K}) = \emptyset$.
   - (b) If $\alpha =_{NF} \alpha_m + \cdots + \alpha_0$ $(m > 0)$ with $\{\alpha_i : i \le m\} \subset OT$, then
     $\alpha \in OT$, and $m_k(\alpha) = 0$ for any $k$. $K_\delta(\alpha) = K_\delta(\alpha_0, \dots, \alpha_m)$.
   - (c) If $\alpha =_{NF} \varphi\beta\gamma$ with $\{\beta, \gamma\} \subset OT \cap \mathbb{K}$, then $\alpha \in OT$,
     and $m_k(\alpha) = 0$ for any $k$. $K_\delta(\alpha) = K_\delta(\beta, \gamma)$.
   - (d) If $\alpha =_{NF} \omega^\beta$ with $\mathbb{K} < \beta \in OT$, then $\alpha \in OT$, and $m_k(\alpha) = 0$
     for any $k$. $K_\delta(\alpha) = K_\delta(\beta)$.
   - (e) If $\alpha =_{NF} \Omega_\beta$ with $\beta \in OT \cap \mathbb{K}$, then $\alpha \in OT$. $m_2(\alpha) = 1$,
     $m_k(\alpha) = 0$ for any $k > 2$ if $\beta$ is a successor ordinal. Otherwise $m_k(\alpha) = 0$ for
     any $k$. In each case $K_\delta(\alpha) = K_\delta(\beta)$.
   - (f) Let $\alpha = \psi_\pi(a) := \psi^{\vec 0}_\pi(a)$ where $\pi$ is a regular term, i.e., either
     $\pi = \mathbb{K}$ or $\vec m(\pi) \ne \vec 0$, and $K_\alpha(\pi, a) < a$.
     Then $\alpha = \psi_\pi(a) \in OT$. Let $m_k(\alpha) = 0$ for any $k$.
     $K_\delta(\psi_\pi(a)) = \emptyset$ if $\alpha < \delta$. $K_\delta(\psi_\pi(a)) = \{a\} \cup K_\delta(a, \pi)$ otherwise.
   - (g) Let $\alpha = \psi^{\vec\nu}_{\mathbb{K}}(a)$ with $\vec\nu = \vec 0 * (b)$ $(lh(\vec\nu) = N - 2)$ and
     $b, a \in OT$ such that $0 < b \le a$ and $K_\alpha(b, a) < a$.
     Then $\alpha = \psi^{\vec\nu}_{\mathbb{K}}(a) \in OT$. Let $m_{N-1}(\alpha) = b$, $m_k(\alpha) = 0$ for $k < N - 1$.
     $K_\delta(\psi^{\vec\nu}_{\mathbb{K}}(a)) = \emptyset$ if $\alpha < \delta$.
     $K_\delta(\psi^{\vec\nu}_{\mathbb{K}}(a)) = \{a\} \cup \bigcup\{K_\delta(\gamma) : \gamma \in K(\nu)\}$ otherwise.
   - (h) Let $\pi \in OT \cap \mathbb{K}$ be such that $m_{k+1}(\pi) \ne 0$ and $\forall i > k + 1\,(m_i(\pi) = 0)$
     for a $k$ $(2 \le k \le N - 2)$, and $b, a \in OT$ such that $0 < b \le a$. Let
     $\vec\nu = (\nu_2, \dots, \nu_{N-1})$ be the sequence defined by $\forall i < k\,(\nu_i = m_i(\pi))$,
     $\nu_k = m_k(\pi) + \Lambda^{m_{k+1}(\pi)} b$, and $\forall i > k\,(\nu_i = 0)$.
     Then $\alpha = \psi^{\vec\nu}_\pi(a) \in OT$ if $K_\alpha(\pi, a, b) \cup K_\alpha(K(\vec m(\pi))) < a$. Let
     $m_i(\alpha) = \nu_i$ for each $i$. $K_\delta(\psi^{\vec\nu}_\pi(a)) = \emptyset$ if $\alpha < \delta$.
     Otherwise $K_\delta(\psi^{\vec\nu}_\pi(a)) = \{a\} \cup K_\delta(a, \pi) \cup \bigcup\{K_\delta(b) : b \in K(\vec\nu)\}$.
   - (i) Let $\pi \in OT \cap \mathbb{K}$ be such that $m_2(\pi) \ne 0$ and $\forall i > 2\,(m_i(\pi) = 0)$, and
     $a \in OT$. Let $\vec 0 \ne \vec\nu = (\nu_2, \dots, \nu_{N-1}) \in SD$ be a sequence of ordinal terms
     $\nu_i \in E$ such that $\vec\nu <_{sp} m_2(\pi)$.
     Then $\alpha = \psi^{\vec\nu}_\pi(a)$ [$\in OT$] if $K_\alpha(\pi, a) < a$, and
     $$\forall k\,(K_\alpha(\nu_k) < \max K(\nu_k)) \tag{4}$$
     Let $m_i(\alpha) = \nu_i$ for each i.
     $K_\delta(\psi^{\vec\nu}_\pi(a)) = \emptyset$ if $\alpha < \delta$. Otherwise
     $K_\delta(\psi^{\vec\nu}_\pi(a)) = \{a\} \cup K_\delta(a, \pi) \cup \bigcup\{K_\delta(b) : b \in K(\vec\nu)\}$.

Let $\{\pi, a, \xi\} \subset \mathcal{H}_a(\pi)$. Then $\xi = m_k(\pi)$ is intended to be equivalent to
$\pi \in Mh^a_k(\xi)$. For Definition 3.1.2h, see Corollary 2.12, and for Definition 3.1.2i, see
Proposition 2.13.

## Proposition 3.2

For each Mahlo term $\alpha = \psi^{\vec\nu}_\pi(a) \in OT$, $\vec m(\alpha) = \vec\nu \in SD$ for the class
$SD$ in Definition 2.20.

## Proposition 3.3

For any $\alpha \in OT$ and any $\delta$ such that $\delta = 0, \mathbb{K}$ or $\delta = \psi^{\vec\nu}_\pi(b)$
for some $\pi, b, \vec\nu$: $\alpha \in \mathcal{H}_\gamma(\delta) \Leftrightarrow K_\delta(\alpha) < \gamma$.

**Proof.** By induction on $\ell\alpha$. ∎

## Lemma 3.4

$(OT, <)$ is a computable notation system of ordinals. In particular the order type of the initial
segment $\{\alpha \in OT : \alpha < \Omega_1\}$ is less than $\omega_1^{CK}$.

Specifically each of $\alpha < \beta$ and $\alpha = \beta$ is decidable for $\alpha, \beta \in OT$, and
$\alpha \in OT$ is decidable for terms $\alpha$ over symbols $\{0, \mathbb{K}, \Lambda, +, \omega, \varphi, \Omega, \psi\}$.

**Proof.** These are shown simultaneously referring to Propositions 2.19 and 3.3. We give recursive
definitions only for terms $\Omega_\alpha, \psi^{\vec\nu}_\kappa(a) \in OT$.

First $\Omega_{\psi^{\vec\nu}_\kappa(a)} = \psi^{\vec\nu}_\kappa(a)$, i.e.,
$\Omega_\alpha < \psi^{\vec\nu}_\kappa(a) \Leftrightarrow \alpha < \psi^{\vec\nu}_\kappa(a)$,
$\psi^{\vec\nu}_\kappa(a) < \Omega_\alpha \Leftrightarrow \psi^{\vec\nu}_\kappa(a) < \alpha$.
Next $\Omega_\alpha < \psi_{\Omega_{\alpha+1}}(a) < \Omega_{\alpha+1}$.

Finally for $\psi^{\vec\nu}_\pi(b), \psi^{\vec\xi}_\kappa(a) \in OT$, $\psi^{\vec\nu}_\pi(b) < \psi^{\vec\xi}_\kappa(a)$ iff
one of the following cases holds:

1. $\pi \le \psi^{\vec\xi}_\kappa(a)$.
2. $b < a$, $\psi^{\vec\nu}_\pi(b) < \kappa$, and $K_{\psi^{\vec\xi}_\kappa(a)}(\{\pi, b\} \cup K(\vec\nu)) < a$.
3. $b \ge a$, and $b \le K_{\psi^{\vec\nu}_\pi(b)}(\{\kappa, a\} \cup K(\vec\xi))$.
4. $b = a$, $\pi = \kappa$, $K_{\psi^{\vec\xi}_\kappa(a)}(K(\vec\nu)) < a$, and $\vec\nu <_{lx,2} \vec\xi$.

∎

(See `ERRATA.md` #2 for how these four clauses relate to the six of Proposition 2.19.)

## Proposition 3.5

1. Let $\beta = \psi^{\vec\nu}_\pi(b)$ with $\pi = \psi^{\vec\xi}_\kappa(a)$. Then $a < b$.
2. For $\alpha = \psi^{\vec\nu}_\pi(a) \in OT$, $\max K(\vec\nu) \le a$ holds.

**Proof.**

3.5.1. Let $\beta = \psi^{\vec\nu}_\pi(b)$ with $\pi = \psi^{\vec\xi}_\kappa(a)$. Then
$K_\beta(\{\pi, b\} \cup K(\vec\nu)) < b$. On the other hand we have $\beta < \pi$. Hence $a \in K_\beta(\pi) < b$.

3.5.2. By induction on $\ell\alpha$. We have $c < a$ by Proposition 3.5.1 when $\pi = \psi^{\vec\mu}_\sigma(c)$.

When $\alpha$ is constructed by Definition 3.1.2h, $\nu_k = m_k(\pi) + \Lambda^{m_{k+1}(\pi)} b$ holds for
$b \le a$. By IH we have $\max K(\vec m(\pi)) \le c < a$ when $\pi = \psi^{\vec\mu}_\sigma(c)$.

Suppose $\alpha$ is constructed by Definition 3.1.2i. We obtain $\vec\nu <_{sp} m_2(\pi)$, and hence
$\max K(\vec\nu) \le \max K(m_2(\pi)) \le c < a$ by IH. ∎
