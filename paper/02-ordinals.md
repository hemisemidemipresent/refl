# §2 Ordinals for $\Pi_N$-reflection

> Not formalizable in Lean (needs a $\Pi^1_{N-2}$-indescribable cardinal). Read it for the
> *intended meaning* of OT and of the combinatorial relations on sequences (Def 2.1, 2.15,
> 2.17, 2.20), which **are** formalized syntactically in `Refl/OT/Seq.lean`.

In this section we work in the set theory $\mathsf{ZFLK}_N$ obtained from $\mathsf{ZFL} = \mathsf{ZF} + (V = L)$
by adding the axiom $\exists \mathbb{K}$ ($\mathbb{K}$ is $\Pi^1_{N-2}$-indescribable) for a fixed integer
$N \ge 3$. For ordinals $\alpha$, $\varepsilon(\alpha)$ denotes the least epsilon number above $\alpha$.

Let $ORD \subset V$ denote the class of ordinals, $\mathbb{K}$ the least $\Pi^1_{N-2}$-indescribable
cardinal, and $Reg$ the set of regular ordinals below $\mathbb{K}$. $\Theta$ denotes finite sets of
ordinals $\le \mathbb{K}$. $u, v, w, x, y, z, \dots$ range over sets in the universe,
$a, b, c, \alpha, \beta, \gamma, \dots$ range over ordinals $< \Lambda$,
$\xi, \zeta, \nu, \mu, \iota, \dots$ range over ordinals $< \varepsilon(\Lambda) = \varepsilon_{\mathbb{K}+2}$,
$\vec\xi, \vec\zeta, \vec\nu, \vec\mu, \vec\iota, \dots$ range over finite sequences over ordinals
$< \varepsilon(\Lambda)$, and $\pi, \kappa, \rho, \sigma, \tau, \lambda, \dots$ range over regular
ordinals. $\theta$ denotes formulas.

Let $\vec\xi = (\xi_0, \dots, \xi_{m-1})$ be a sequence of ordinals. The *length* $lh(\vec\xi) := m$.
Sequences consisting of a single element $(\xi)$ are identified with the ordinal $\xi$, and
$\emptyset$ denotes the empty sequence. $\vec 0$ denotes ambiguously a zero-sequence
$(0, \dots, 0)$ with its length $0 \le lh(\vec 0) \le N - 1$.
$\vec\xi * \vec\mu = (\xi_0, \dots, \xi_{m-1}, \mu_0, \dots, \mu_{n-1})$ denotes concatenation.

$\Lambda = \varepsilon(\mathbb{K}) = \varepsilon_{\mathbb{K}+1}$ denotes the next epsilon number above the
least $\Pi^1_{N-2}$-indescribable cardinal $\mathbb{K}$, and $\varepsilon(\Lambda) = \varepsilon_{\mathbb{K}+2}$
the next epsilon number above $\Lambda$.

## Definition 2.1

For a non-zero ordinal $\xi < \varepsilon(\Lambda)$, its Cantor normal form with base $\Lambda$ is
uniquely determined as
$$\xi =_{NF} \sum_{i \le m} \Lambda^{\xi_i} a_i = \Lambda^{\xi_m} a_m + \cdots + \Lambda^{\xi_0} a_0 \tag{1}$$
where $\xi_m > \cdots > \xi_0$, $0 < a_i < \Lambda$.

1. $K(\xi) = \{a_i : i \le m\} \cup \bigcup\{K(\xi_i) : i \le m\}$ is the set of *components* of
   $\xi$, with $K(0) = \emptyset$. For a sequence $\vec\xi = (\xi_0, \dots, \xi_{n-1})$ of ordinals
   $\xi_i < \varepsilon(\Lambda)$, $K(\vec\xi) := \bigcup\{K(\xi_i) : i < n\}$.
2. For $\xi > 1$, $te(\xi) = \xi_0$ in (1) is the *tail exponent*, and $he(\xi) = \xi_m$ is the
   *head exponent* of $\xi$. The *head* $Hd(\xi) := \Lambda^{\xi_m} a_m$, and the *tail*
   $Tl(\xi) := \Lambda^{\xi_0} a_0$ of $\xi$.
3. $he^{(i)}(\xi)$ is the $i$-th head exponent of $\xi$, defined recursively by
   $he^{(0)}(\xi) = \xi$, $he^{(i+1)}(\xi) = he(he^{(i)}(\xi))$. The $i$-th tail exponent
   $te^{(i)}(\xi)$ is defined similarly.
4. $\zeta$ is a *part* of $\xi$, denoted $\zeta \le_{pt} \xi$, iff
   $\zeta =_{NF} \sum_{i \ge n} \Lambda^{\xi_i} a_i = \Lambda^{\xi_m} a_m + \cdots + \Lambda^{\xi_n} a_n$
   for an $n$ $(0 \le n \le m + 1)$. $\zeta <_{pt} \xi :\Leftrightarrow \zeta \le_{pt} \xi \,\&\, \zeta \ne \xi$.
5. A sequence $\vec\mu = (\mu_0, \dots, \mu_n)$ is an *iterated tail part* of $\xi$, denoted
   $\vec\mu \subset_{pt} \xi$, iff $\mu_0 \le_{pt} \xi \,\&\, \forall i < n\,(\mu_{i+1} \le_{pt} te(\mu_i))$.
6. $\vec\nu = (\nu_0, \dots, \nu_n) * \vec 0 < \xi$ iff there exists a sequence
   $\vec\mu = (\mu_0, \dots, \mu_n)$ such that $\vec\mu \subset_{pt} \xi$ and $\nu_i < \mu_i$ for every $i \le n$.
7. Let $\vec\nu = (\nu_0, \dots, \nu_n)$ and $\vec\xi = (\xi_0, \dots, \xi_n)$ be sequences of the
   same length, and $0 \le k \le n$.
   $\vec\nu <_k \vec\xi :\Leftrightarrow \forall i < k\,(\nu_i \le \xi_i) \wedge (\nu_k, \dots, \nu_n) < \xi_k$.
8. $\zeta$ is a *step-down* of $\xi$, denoted $\zeta <_{sd} \xi$, iff
   $\zeta = \Lambda^{\xi_m} a_m + \cdots + \Lambda^{\xi_1} a_1 + \Lambda^{\xi_0} b + \nu$ for some ordinals
   $b < a_0$ and $\nu < \Lambda^{\xi_0}$.
9. $\vec\nu = (\nu_0, \dots, \nu_n) * \vec 0 <_{sd} \xi$ iff $\nu_i <_{sd} te^{(i)}(\xi)$ for every $i \le n$.
10. $\zeta \le_{sp} \xi :\Leftrightarrow \exists \mu \le_{pt} \xi\,(\zeta \le_{sd} \mu)$, and
    $\zeta <_{sp} \xi :\Leftrightarrow \exists \mu \le_{pt} \xi\,(\zeta <_{sd} \mu)$.
11. $\vec\nu <_{sp} \xi$ iff $\vec\nu <_{sd} \mu$ for a $\mu \le_{pt} \xi$.
    Let $p(\vec\nu, \xi)$ denote the number $p$ $(0 \le p < m)$ such that
    $\xi =_{NF} \mu + \sum_{i<p} \Lambda^{\xi_i} a_i$ for $\mu = \Lambda^{\xi_m} a_m + \cdots + \Lambda^{\xi_p} a_p$
    and $\vec\nu <_{sd} \mu$.

Note that $(\nu) * \vec 0 < \xi \Leftrightarrow \nu < \xi$, and
$(\xi, te(\xi), te^{(2)}(\xi), \dots) \subset_{pt} \xi$. Also $\zeta <_{sd} \xi \Leftrightarrow \zeta < \xi$ if $\xi < \Lambda$.

## Proposition 2.2

$\xi < \mu < \varepsilon(\Lambda) \Rightarrow te(\xi) \le he(\xi) \le he(\mu)$.

## Proposition 2.3

$\vec\nu < \xi \le \zeta \Rightarrow \vec\nu < \zeta$.

**Proof** by induction on the length $n = lh(\vec\nu)$. Let $\vec\mu = (\mu_0, \dots, \mu_{n-1})$ be a
sequence for $\vec\nu = (\nu_0, \dots, \nu_{n-1})$ such that $\vec\mu \subset_{pt} \xi$ and
$\forall i \le n-1\,(\nu_i < \mu_i)$, cf. Definition 2.1.6.

If $n = 1$, then $\nu_0 < \mu_0 \le_{pt} \xi \le \zeta$. $\nu_0 < \zeta \le_{pt} \zeta$ yields $\vec\nu = (\nu_0) < \zeta$.

Let $n > 1$. We have $(\nu_1, \dots, \nu_{n-1}) < te(\mu_0)$ with $(\mu_1, \dots, \mu_{n-1}) \subset_{pt} te(\mu_0)$.
We show the existence of a $\lambda$ such that $\mu_0 \le \lambda \le_{pt} \zeta$ and $te(\mu_0) \le te(\lambda)$.
Then IH yields $(\nu_1, \dots, \nu_{n-1}) < te(\lambda)$, and $\vec\nu < \zeta$ follows.

If $\mu_0 \le_{pt} \zeta$, then $\lambda = \mu_0$ works. Suppose $\mu_0 \not\le_{pt} \zeta$. On the other hand
we have $\mu_0 \le_{pt} \xi \le \zeta$. This means that $\xi < \zeta$ and there exists a
$\lambda \le_{pt} \zeta$ such that $\mu_0 < \lambda$ and $te(\mu_0) \le te(\lambda)$. ∎

## 2.1 Ordinals

## Definition 2.4

1. For $i < \omega$ and $\xi < \varepsilon(\Lambda)$, $\Lambda_i(\xi)$ is defined recursively by
   $\Lambda_0(\xi) = \xi$ and $\Lambda_{i+1}(\xi) = \Lambda^{\Lambda_i(\xi)}$.
2. For $A \subset ORD$, limit ordinals $\alpha$ and $i \ge 0$, let $\alpha \in M_{2+i}(A)$ iff
   $A \cap \alpha$ is $\Pi^1_i$-indescribable in $\alpha$.
3. $\kappa^+$ denotes the next regular ordinal above $\kappa$.
4. $\Omega_\alpha := \omega_\alpha$ for $\alpha > 0$, $\Omega_0 := 0$, and $\Omega = \Omega_1$.

Define simultaneously classes $\mathcal{H}_\alpha(X)$, $Mh^\alpha_k(\xi)$, and ordinals
$\psi^{\vec\xi}_\kappa(\alpha)$ as follows. These are $\Sigma_1$-definable as a fixed point in
$\mathsf{ZFL}$, cf. Proposition 2.7.

Let $a < \Lambda$, and $\varphi$ denote the binary Veblen function. We define a Skolem hull
$\mathcal{H}_a(X)$ of $\{0, \mathbb{K}\} \cup X$ under the functions $+$, $\alpha \mapsto \omega^\alpha$,
$(\alpha, \beta) \mapsto \varphi\alpha\beta$ $(\alpha, \beta < \mathbb{K})$, $\alpha \mapsto \Omega_\alpha$
$(\alpha < \mathbb{K})$ and $\psi$-functions. $Reg$ denotes the set of regular ordinals $\le \mathbb{K}$.

## Definition 2.5

$\mathcal{H}_a[Y](X) := \mathcal{H}_a(Y \cup X)$ for sets $Y \subset \mathbb{K}$.

1. (Inductive definition of $\mathcal{H}_a(X)$.)
   - (a) $\{0, \mathbb{K}\} \cup X \subset \mathcal{H}_a(X)$.
   - (b) $x, y \in \mathcal{H}_a(X) \Rightarrow x + y \in \mathcal{H}_a(X)$, $x \in \mathcal{H}_a(X) \Rightarrow \omega^x \in \mathcal{H}_a(X)$,
     and $x, y \in \mathcal{H}_a(X) \cap \mathbb{K} \Rightarrow \varphi x y \in \mathcal{H}_a(X)$.
   - (c) $\mathbb{K} > \alpha \in \mathcal{H}_a(X) \Rightarrow \Omega_\alpha \in \mathcal{H}_a(X)$.
   - (d) If $\pi \in \mathcal{H}_a(X) \cap Reg$ and $b \in \mathcal{H}_a(X) \cap a$, then $\psi_\pi(b) \in \mathcal{H}_a(X)$.
   - (e) If $\{b, \xi\} \subset \mathcal{H}_a(X)$ with $\xi \le b < a$, then
     $\kappa = \psi^{\vec 0 * (\xi)}_{\mathbb{K}}(b) \in \mathcal{H}_a(X)$, where $lh(\vec 0) = N - 3$.
   - (f) Let $\{\pi, b, c\} \subset \mathcal{H}_a(X)$ with $\pi < \mathbb{K}$, $2 \le k < N - 1$ an integer, and
     $\vec\xi = (\xi_2, \dots, \xi_k, \xi_{k+1}) * \vec 0$ a sequence of ordinals $\xi_i < \varepsilon(\Lambda)$
     with $lh(\vec 0) = N - 2 - k$ such that $\xi_{k+1} \ne 0$ and $K(\vec\xi) \subset \mathcal{H}_a(X)$.
     Assume $\max(K(\vec\xi) \cup \{c\}) \le b < a$, and $\pi \in Mh^b_2(\vec\xi)$.
     Then $\kappa = \psi^{\vec\nu}_\pi(b) \in \mathcal{H}_a(X)$ for the sequence
     $\vec\nu = (\xi_2, \dots, \xi_k + \Lambda^{\xi_{k+1}} c) * \vec 0$ with $lh(\vec 0) = N - 1 - k$.
   - (g) Let $\{\pi, b\} \subset \mathcal{H}_a(X)$ with $\pi < \mathbb{K}$, and $0 \ne \xi < \varepsilon(\Lambda)$ an
     ordinal with $K(\xi) \subset \mathcal{H}_a(X)$. Let $\vec\nu = (\nu_2, \dots, \nu_{N-1})$ be a sequence of
     ordinals $< \varepsilon(\Lambda)$ such that $K(\vec\nu) \subset \mathcal{H}_a(X)$. Assume
     $\max K(\vec\nu) \le b < a$, $K(\vec\nu) \subset \mathcal{H}_b(\pi)$, $\pi \in Mh^b_2(\xi)$, and
     $\vec\nu < \xi$, cf. Definition 2.1.6. Then $\kappa = \psi^{\vec\nu}_\pi(b) \in \mathcal{H}_a(X)$.

2. (Definitions of $Mh^a_k(\xi)$ and $Mh^a_k(\vec\xi)$.)
   First let $\mathbb{K} \in Mh^a_N(0) :\Leftrightarrow \mathbb{K} \in M_N \Leftrightarrow \mathbb{K}$ is
   $\Pi^1_{N-2}$-indescribable.

   The classes $Mh^a_k(\xi)$ are defined for $2 \le k < N$, ordinals $a < \Lambda$, $\xi < \varepsilon(\Lambda)$.
   Let $\pi$ be a regular ordinal $\le \mathbb{K}$. Then for $\xi > 0$
   $$\pi \in Mh^a_k(\xi) :\Leftrightarrow \{\pi, a\} \cup K(\xi) \subset \mathcal{H}_a(\pi) \;\&\;
   \forall \vec\nu < \xi\,\big(K(\vec\nu) \subset \mathcal{H}_a(\pi) \Rightarrow \pi \in M_k(Mh^a_k(\vec\nu))\big) \tag{2}$$
   where $\vec\nu = (\nu_k, \dots, \nu_n)$ $(2 \le k \le n \le N - 1)$ varies through non-empty
   sequences of ordinals $< \varepsilon(\Lambda)$ and
   $$\pi \in Mh^a_k(\vec\nu) :\Leftrightarrow \pi \in \bigcap_{k \le i \le n} Mh^a_i(\nu_i).$$
   By convention, for $2 \le k < N$, $\pi \in Mh^a_k(0) :\Leftrightarrow \pi \in Mh^a_2(\emptyset)
   :\Leftrightarrow \pi$ is a limit ordinal. Note that by letting $\vec\nu = (0)$,
   $\pi \in Mh^a_k(\xi) \Rightarrow \pi \in M_k$ for $\xi > 0$. Also $\vec 0 < 1$, and $Mh^a_k(1) = M_k$.

3. (Definition of $\psi^{\vec\xi}_\pi(a)$.)
   Let $a < \Lambda$, $\pi \le \mathbb{K}$ a regular ordinal and $\vec\xi$ a sequence of ordinals
   $< \varepsilon(\Lambda)$ such that $lh(\vec\xi) = N - 2$. Then let
   $$\psi^{\vec\xi}_\pi(a) := \min(\{\pi\} \cup \{\kappa \in Mh^a_2(\vec\xi) \cap \pi :
   \mathcal{H}_a(\kappa) \cap \pi \subset \kappa,\ K(\vec\xi) \cup \{\pi, a\} \subset \mathcal{H}_a(\kappa)\}) \tag{3}$$
   Let $\psi_\pi a := \psi^{\vec 0}_\pi a$, where $lh(\vec 0) = N - 2$, $Mh^a_2(\vec 0) = Lim$, and
   $\pi \in M_2$, i.e., $\pi$ is a regular ordinal.

Note that $\pi \in Mh^a_k(\xi) \Rightarrow \forall \nu < \xi\,(\pi \in M_k(Mh^a_k(\nu)))$, since
$(\nu) < \xi$ holds with $(\xi) \subset_{pt} \xi$ for $\nu < \xi$.

## Proposition 2.6

$b + c \in \mathcal{H}_a[\Theta](d) \Rightarrow c \in \mathcal{H}_a[\Theta](d)$, and
$\omega^c \in \mathcal{H}_a[\Theta](d) \Rightarrow c \in \mathcal{H}_a[\Theta](d)$.

## Proposition 2.7

Each of $x = \mathcal{H}_a(y)$ $(a < \Lambda, y < \mathbb{K})$, $x = \psi_\kappa a$, $x \in Mh^a_k(\xi)$ and
$x = \psi^{\vec\xi}_\kappa(a)$ is a $\Sigma_1$-predicate as fixed points in $\mathsf{ZFL}$.

**Proof.** This is seen from the facts that there exists a universal $\Pi^1_n$-formula, and by using
it, $\alpha \in M_n(x)$ iff $\langle L_\alpha, \in\rangle \models m_n(x \cap L_\alpha)$ for some
$\Pi^1_{n+1}$-formula $m_n(R)$ with a unary predicate $R$. ∎

Let $A(a)$ denote the conjunction of $\forall u < \mathbb{K}\,\exists! x\,[x = \mathcal{H}_a(u)]$, and
$\forall \vec\xi\,\forall x\,(\max K(\vec\xi) \le a \,\&\, K(\vec\xi) \cup \{\kappa, a\} \subset x = \mathcal{H}_a(\kappa)
\to \exists! b \le \kappa\,(b = \psi^{\vec\xi}_\kappa(a)))$, where $lh(\vec\xi) = N - 2$.

Since the cardinality of the set $\mathcal{H}_{\varepsilon_{\mathbb{K}+1}}(\pi)$ is $\pi$ for any infinite
cardinal $\pi \le \mathbb{K}$, pick an injection $f : \mathcal{H}_\Lambda(\mathbb{K}) \to \mathbb{K}$ so that
$f''\mathcal{H}_\Lambda(\pi) \subset \pi$ for any weakly inaccessible $\pi \le \mathbb{K}$.

## Lemma 2.8

1. $\forall a < \Lambda\, A(a)$.
2. $\pi \in Mh^a_k(\xi)$ is a $\Pi^1_{k-1}$-class on $L_\pi$ uniformly for weakly inaccessible cardinals
   $\pi \le \mathbb{K}$ and $a, \xi$. This means that for each $k$ there exists a $\Pi^1_{k-1}$-formula
   $mh^a_k(x)$ such that $\pi \in Mh^a_k(\xi)$ iff $L_\pi \models mh^a_k(\xi)$ for any weakly
   inaccessible cardinal $\pi \le \mathbb{K}$ with $f''(\{a\} \cup K(\xi)) \subset L_\pi$.
3. $\mathbb{K} \in Mh^\alpha_{N-1}(\Lambda) \cap M_{N-1}(Mh^\alpha_{N-1}(\Lambda))$.

**Proof.**

2.8.1. We show that $A(a)$ is progressive, i.e., $\forall a < \Lambda\,[\forall c < a\, A(c) \to A(a)]$.
Assume $\forall c < a\, A(c)$ and $a < \Lambda$. $\forall b < \mathbb{K}\,\exists! x\,[x = \mathcal{H}_a(b)]$
follows from IH in $\mathsf{ZFL}$. $\exists! b \le \kappa\,(b = \psi^{\vec\xi}_\kappa a)$ follows from this.

2.8.2. Let $\pi$ be a weakly inaccessible cardinal with $f''(\{a\} \cup K(\xi)) \subset L_\pi$. Let $f$ be
an injection such that $f''\mathcal{H}_\Lambda(\pi) \subset L_\pi$. Then for
$\forall \alpha \in K(\xi)\,(f(\alpha) \in f''\mathcal{H}_\alpha(\pi))$, $\pi \in Mh^a_k(\xi)$ iff for any
$f(\vec\nu) = (f(\nu_k), \dots, f(\nu_{N-1}))$, each of $f(\nu_i) \in L_\pi$, if
$\forall \alpha \in K(\vec\nu)\,(f(\alpha) \in f''\mathcal{H}_a(\pi))$ and $\vec\nu < \xi$, then
$\pi \in M_k(Mh^a_k(\vec\nu))$, where $f''\mathcal{H}_a(\pi) \subset L_\pi$ is a class in $L_\pi$.

2.8.3. We show the following $B(a)$ is progressive in $a < \Lambda$:
$$B(a) :\Leftrightarrow \mathbb{K} \in Mh^\alpha_{N-1}(a) \cap M_{N-1}(Mh^\alpha_{N-1}(a))$$
Note that $a \in \mathcal{H}_a(\mathbb{K})$ holds for any $a < \Lambda$.

Suppose $\forall b < a\, B(b)$. We have to show that $Mh^\alpha_{N-1}(a)$ is $\Pi^1_{N-3}$-indescribable in
$\mathbb{K}$. It is easy to see that if $\pi \in M_{N-1}(Mh^\alpha_{N-1}(a))$, then
$\pi \in Mh^\alpha_{N-1}(a)$ by induction on $\pi$. Let $\theta(u)$ be a $\Pi^1_{N-3}$-formula such that
$L_{\mathbb{K}} \models \theta(u)$.

By IH we have $\forall b < a\,[\mathbb{K} \in M_{N-1}(Mh^\alpha_{N-1}(b))]$. In other words,
$\mathbb{K} \in Mh^\alpha_{N-1}(a)$, i.e., $L_{\mathbb{K}} \models mh^\alpha_{N-1}(a)$, where
$mh^\alpha_{N-1}(a)$ is a $\Pi^1_{N-2}$-sentence in Proposition 2.8.2. Since the universe $L_{\mathbb{K}}$ is
$\Pi^1_{N-2}$-indescribable, pick a $\pi < \mathbb{K}$ such that $L_\pi$ enjoys the $\Pi^1_{N-2}$-sentence
$\theta(u) \wedge mh^\alpha_{N-1}(a)$, and $\{f(\alpha), f(a)\} \subset L_\pi$. Therefore
$\pi \in Mh^\alpha_{N-1}(a)$ and $L_\pi \models \theta(u)$. Thus $\mathbb{K} \in M_{N-1}(Mh^\alpha_{N-1}(a))$. ∎

(**[?]** the paper writes the superscript as $\alpha$ in 2.8.3 and Lemma 2.8.3, presumably the
same as $a$.)

## 2.2 Normal forms in ordinal notations

In this subsection we introduce an *irreducibility* of sequences, which is needed to define a
normal form in ordinal notations.

## Proposition 2.9

$\pi \in Mh^a_k(\zeta) \,\&\, \xi \le \zeta \Rightarrow \pi \in Mh^a_k(\xi)$.

**Proof.** (2) for $\pi \in Mh^a_k(\xi)$ in Definition 2.5.2 follows from $\pi \in Mh^a_k(\zeta)$ and
Proposition 2.3. ∎

## Lemma 2.10

(Cf. Lemma 3 in [1].) Assume $\mathbb{K} \ge \pi \in Mh^a_k(\xi) \cap Mh^a_{k+1}(\xi_0)$ with
$2 \le k \le N - 1$, $he(\mu) \le \xi_0$ and $\{a\} \cup K(\mu) \subset \mathcal{H}_a(\pi)$. Then
$\pi \in Mh^a_k(\xi + \mu)$ holds. Moreover if $\pi \in M_{k+1}$, then
$\pi \in M_{k+1}(Mh^a_k(\xi + \mu))$ holds.

**Proof.** Suppose $\pi \in Mh^a_k(\xi) \cap Mh^a_{k+1}(\xi_0)$ and $K(\mu) \subset \mathcal{H}_a(\pi)$ with
$he(\mu) \le \xi_0$. We show $\pi \in Mh^a_k(\xi + \mu)$ by induction on ordinals $\mu$. First note that
if $b \in \mathcal{H}_a(\pi)$, then $f(b) \in f''\mathcal{H}_\Lambda(\pi) \subset L_\pi$. We have
$K(\xi + \mu) \subset \mathcal{H}_a(\pi)$. $\pi \in M_{k+1}(Mh^a_k(\xi + \mu))$ follows from
$\pi \in Mh^a_k(\xi + \mu)$ and $\pi \in M_{k+1}$.

Let $(\zeta) * \vec\nu < \xi + \mu$ and $K(\zeta) \cup K(\vec\nu) \subset \mathcal{H}_a(\pi)$ for
$\vec\nu = (\nu_0, \dots, \nu_{n-1})$. We need to show that $\pi \in M_k(Mh^a_k((\zeta) * \vec\nu))$. By
Definition 2.1.6, let $(\zeta_0) * (\mu_0, \dots, \mu_{n-1})$ be a sequence such that
$\zeta < \zeta_0 \le_{pt} \xi + \mu$, $\mu_0 \le_{pt} te(\zeta_0)$, $\forall i \le n-1\,(\nu_i < \mu_i)$, and
$\forall i < n-1\,(\mu_{i+1} \le_{pt} te(\mu_i))$.

If $\zeta_0 \le_{pt} \xi$, then $(\zeta) * \vec\nu < \xi$, and $\pi \in M_k(Mh^a_k((\zeta) * \vec\nu))$ by
$\pi \in Mh^a_k(\xi)$.

Let $\zeta_0 = \xi + \zeta_1$ with $0 < \zeta_1 \le_{pt} \mu$. If $\zeta_1 <_{pt} \mu$, then by IH with
$he(\zeta_1) = he(\mu)$ we have $\pi \in Mh^a_k(\zeta_0)$. On the other hand we have
$(\zeta) * \vec\nu < \zeta_0$. Hence $\pi \in M_k(Mh^a_k((\zeta) * \vec\nu))$.

Finally consider the case when $0 < \zeta_1 = \mu$. Then we obtain
$\vec\nu < te(\xi + \mu) = te(\mu) \le he(\mu) \le \xi_0$. $\pi \in Mh^a_{k+1}(\xi_0)$ with
Proposition 2.9 yields $\pi \in M_{k+1}(Mh^a_{k+1}(\vec\nu))$.

On the other side we see $\pi \in Mh^a_k(\zeta)$ as follows. We have $\zeta < \xi + \mu$. If
$\zeta \le \xi$, then this follows from $\pi \in Mh^a_k(\xi)$ and Proposition 2.9, and if
$\zeta = \xi + \lambda < \xi + \mu$, then IH yields $\pi \in Mh^a_k(\zeta)$.

Since $\pi \in Mh^a_k(\zeta)$ is a $\Pi^1_{k-1}$-sentence holding on $L_\pi$ by Lemma 2.8.2 and
$\{a\} \cup K(\zeta) \subset \mathcal{H}_a(\pi)$, we obtain $\pi \in M_{k+1}(Mh^a_k((\zeta) * \vec\nu))$,
a fortiori $\pi \in M_k(Mh^a_k((\zeta) * \vec\nu))$. ∎

## Definition 2.11

For sequences of ordinals $\vec\xi = (\xi_k, \dots, \xi_{N-1})$ and $\vec\nu = (\nu_k, \dots, \nu_{N-1})$
and $2 \le k, m, n \le N - 1$,
$$Mh^a_m(\vec\nu) \prec_k Mh^a_n(\vec\xi) :\Leftrightarrow \forall \pi \in Mh^a_n(\vec\xi)\,
(\{a, \pi\} \cup K(\vec\nu) \subset \mathcal{H}_a(\pi) \Rightarrow \pi \in M_k(Mh^a_m(\vec\nu))).$$

## Corollary 2.12

Let $\vec\nu$ be a sequence defined from a sequence $\vec\xi$ as follows: $\forall i < k\,(\nu_i = \xi_i)$,
$\forall i > k\,(\nu_i = 0)$, and $\nu_k = \xi_k + \Lambda^{\xi_{k+1}} b$, where $2 \le k < N$,
$b < \Lambda$ and $\xi_{k+1} \ne 0$. Then $Mh^a_2(\vec\nu) \prec_{k+1} Mh^a_2(\vec\xi)$ holds. In particular
if $\pi \in Mh^a_2(\vec\xi)$ and $K(\vec\nu) \cup \{\pi, a\} \subset \mathcal{H}_a(\pi)$, then
$\psi^{\vec\nu}_\pi(a) < \pi$.

**Proof.** This is seen from Lemma 2.10. ∎

## Proposition 2.13

Let $\vec\nu = (\nu_2, \dots, \nu_{N-1})$, $\vec\xi = (\xi_2, \dots, \xi_{N-1})$ be sequences of ordinals
$< \varepsilon(\Lambda)$ such that $\vec\nu <_k \vec\xi$ for an integer $k$ with $2 \le k \le N - 1$.
Then $Mh^a_2(\vec\nu) \prec_k Mh^a_2(\vec\xi)$. In particular if $\pi \in Mh^a_2(\vec\xi)$ and
$K(\vec\nu) \cup \{\pi, a\} \subset \mathcal{H}_a(\pi)$, then $\psi^{\vec\nu}_\pi(a) < \pi$.

**Proof.** Assume $\pi \in Mh^a_2(\vec\xi)$ and $K(\vec\nu) \subset \mathcal{H}_a(\pi)$. We have
$\pi \in Mh^a_k(\xi_k)$. By the definition (2) and $(\nu_k, \dots, \nu_{N-1}) < \xi_k$, we obtain
$\pi \in M_k(\bigcap_{k \le i \le N-1} Mh^a_i(\nu_i))$.

On the other hand we have $\pi \in \bigcap_{i<k} Mh^a_i(\xi_i)$, and hence
$\pi \in \bigcap_{i<k} Mh^a_i(\nu_i)$ by $\forall i < k\,(\nu_i \le \xi_i)$ and Proposition 2.9. Since
$\pi \in \bigcap_{i<k} Mh^a_i(\nu_i)$ is a $\Pi^1_{k-2}$-sentence holding in $L_\pi$, we obtain
$\pi \in M_k(\bigcap_{i \le N-1} Mh^a_i(\nu_i)) = M_k(Mh^a_2(\vec\nu))$, a fortiori
$\pi \in M_2(Mh^a_2(\vec\nu))$.

Suppose $\{\pi, a\} \subset \mathcal{H}_a(\pi)$. The set
$C = \{\kappa < \pi : \mathcal{H}_a(\kappa) \cap \pi \subset \kappa,\ K(\vec\nu) \cup \{\pi, a\} \subset \mathcal{H}_a(\kappa)\}$
is a club subset of the regular cardinal $\pi$. This shows the existence of a
$\kappa \in Mh^a_2(\vec\nu) \cap C \cap \pi$, and hence $\psi^{\vec\nu}_\pi(a) < \pi$ by the definition (3). ∎

## Proposition 2.14

Let $\vec\xi = (\xi_2, \dots, \xi_{N-1})$ be a sequence of ordinals $< \varepsilon(\Lambda)$ such that
$\{\pi, a\} \cup K(\vec\xi) \subset \mathcal{H}_a(\pi)$. Assume $Tl(\xi_i) < \Lambda_k(\xi_{i+k} + 1)$ for
some $i < N - 1$ and $k > 0$. Then $\pi \in Mh^a_2(\vec\xi) \Leftrightarrow \pi \in Mh^a_2(\vec\mu)$, where
$\vec\mu = (\mu_2, \dots, \mu_{N-1})$ with $\mu_i = \xi_i - Tl(\xi_i)$ and $\mu_j = \xi_j$ for $j \ne i$.

**Proof.** When $0 < \xi_i = \Lambda^{\gamma_m} a_m + \cdots + \Lambda^{\gamma_1} a_1 + \Lambda^{\gamma_0} a_0$ with
$\gamma_m > \cdots > \gamma_1 > \gamma_0$, $0 < a_i < \Lambda$,
$\mu_i = \Lambda^{\gamma_m} a_m + \cdots + \Lambda^{\gamma_1} a_1$ for $Tl(\xi_i) = \Lambda^{\gamma_0} a_0$. If
$\xi_i = 0$, then so is $\mu_i = 0$.

Let $\pi \in Mh^a_2(\vec\mu)$ and $Tl(\xi_i) < \Lambda_k(\xi_{i+k} + 1)$. We obtain
$\forall j \le k\,(he^{(j)}(Tl(\xi_i)) < \Lambda_{k-j}(\xi_{i+k} + 1))$, and $he^{(k)}(Tl(\xi_i)) \le \xi_{i+k}$.
On the other hand we have $\pi \in Mh^a_{i+k}(\xi_{i+k})$. From Lemma 2.10 we see inductively that
for any $j < k$, $\pi \in Mh^a_{i+j}(he^{(j)}(Tl(\xi_i)))$. In particular
$\pi \in Mh^a_{i+1}(he(Tl(\xi_i)))$, and once again by Lemma 2.10 and $\pi \in Mh^a_i(\mu_i)$ we obtain
$\pi \in Mh^a_i(\xi_i)$. Hence $\pi \in Mh^a_2(\vec\xi)$. ∎

## Definition 2.15

A sequence of ordinals $\vec\xi = (\xi_2, \dots, \xi_{N-1})$ is said to be **irreducible** iff
$\forall i < N - 1\,\forall k > 0\,(\xi_i > 0 \Rightarrow Tl(\xi_i) \ge \Lambda_k(\xi_{i+k} + 1))$.

## Proposition 2.16

Let $\vec\nu = (\nu_k, \dots, \nu_{N-1}) \ne \vec 0$ be an irreducible sequence, and $k_0 \ge k$ the least
number such that $\nu_{k_0} \ne 0$. Assume $\nu_{k_0} < he^{(k_0 - k)}(\xi)$. Then $\vec\nu < \xi$ holds in
the sense of Definition 2.1.6.

**Proof.** Let $\ell < N - k$ be the largest number such that $\nu_{k+\ell} \ne 0$. We show
$(\nu_k, \dots, \nu_{k+\ell}) < \xi$. Since $\vec\nu$ is irreducible, we have
$\Lambda_i(\nu_{k_0+i} + 1) \le Tl(\nu_{k_0})$. From $\nu_{k_0} < he^{(k_0-k)}(\xi)$ and
$te(\mu) \le he(\mu)$ we obtain
$\nu_{k_0+i} < \nu_{k_0+i} + 1 \le he^{(i)}(\nu_{k_0}) \le he^{(k_0-k+i)}(\xi)$. Let
$(\mu_k, \dots, \mu_{N-1}) \subset_{pt} \xi$ such that $\mu_k = Hd(\xi)$ and
$\mu_{i+1} = he(\mu_i) = te(Hd(\mu_i))$. Then $te(\mu_{k+i}) = he(\mu_{k+i})$ and
$\mu_{k_0+i} = he(\mu_{k_0+i-1}) = he^{(k_0-k+i)}(\xi)$ for $k_0 - k + i > 0$. Therefore
$(\mu_k, \dots, \mu_{k+\ell}) \subset_{pt} \xi$ witnesses $(\nu_k, \dots, \nu_{k+\ell}) < \xi$. ∎

## Definition 2.17

Let $\vec\xi = (\xi_k, \dots, \xi_{N-1})$, $\vec\nu = (\nu_k, \dots, \nu_{N-1})$ and $\vec\nu \ne \vec\xi$. Let
$i \ge k$ be the minimal number such that $\nu_i \ne \xi_i$. Suppose $(\xi_i, \dots, \xi_{N-1}) \ne \vec 0$,
and let $k_1 \ge i$ be the minimal number such that $\xi_{k_1} \ne 0$. Then $\vec\nu <_{lx,k} \vec\xi$ iff one
of the following holds:

1. $(\nu_i, \dots, \nu_{N-1}) = \vec 0$.
2. In what follows assume $(\nu_i, \dots, \nu_{N-1}) \ne \vec 0$, and let $k_0 \ge i$ be the minimal number
   such that $\nu_{k_0} \ne 0$ $(i = \min\{k_0, k_1\})$. Then $\vec\nu <_{lx,k} \vec\xi$ iff one of the
   following holds:
   - (a) $i = k_0 < k_1$ and $he^{(k_1 - k_0)}(\nu_{k_0}) \le \xi_{k_1}$.
   - (b) $k_0 \ge k_1 = i$ and $\nu_{k_0} < he^{(k_0 - k_1)}(\xi_{k_1})$.

## Proposition 2.18

Suppose that both $\vec\nu$ and $\vec\xi$ are irreducible. Then
$\vec\nu <_{lx,k} \vec\xi \Rightarrow Mh^a_k(\vec\nu) \prec_k Mh^a_k(\vec\xi)$.

**Proof.** Let $\pi \in Mh^a_k(\vec\xi)$, $K(\vec\nu) \subset \mathcal{H}_a(\pi)$, and $i \ge k$ the minimal
number such that $\nu_i \ne \xi_i$. We have $\pi \in \bigcap_{k \le j < i} Mh^a_j(\nu_j)$, which is a
$\Pi^1_{i-2}$-sentence holding on $L_\pi$. In the case $\xi_i \ne 0$, it suffices to show that
$\pi \in M_i(\bigcap_{j \ge i} Mh^a_j(\nu_j))$, since then we obtain $\pi \in M_i(Mh^a_k(\vec\nu))$ by
$\pi \in Mh^a_i(\xi_i) \subset M_i$, a fortiori $\pi \in M_k(Mh^a_k(\vec\nu))$.

If $(\nu_i, \dots, \nu_{N-1}) = \vec 0$, then $\xi_i \ne 0$ and $\bigcap_{j \ge i} Mh^a_j(\nu_j)$ denotes the
class of limit ordinals. Obviously $\pi \in M_i(\bigcap_{j \ge i} Mh^a_j(\nu_j))$.

In what follows assume $(\nu_i, \dots, \nu_{N-1}) \ne \vec 0$, and let $k_0 \ge i$ be the minimal number
such that $\nu_{k_0} \ne 0$, and $k_1 \ge i$ the minimal number such that $\xi_{k_1} \ne 0$.

**Case 1.** $k_0 \ge k_1 = i$: Then $\nu_{k_0} < he^{(k_0 - k_1)}(\xi_{k_1})$. Proposition 2.16 yields
$(\nu_{k_0}, \dots, \nu_{N-1}) < \xi_{k_1} = \xi_i$, which in turn yields
$\pi \in M_i(\bigcap_{j \ge i} Mh^a_j(\nu_j))$ by the definition (2) of $\pi \in Mh^a_i(\xi_i)$.

**Case 2.** $i = k_0 < k_1$: Then $he^{(k_1 - i)}(\nu_i) \le \xi_{k_1}$. Also $\nu_{i+p} < he^{(p)}(\nu_i)$
for any $p > 0$ since $\vec\nu$ is irreducible and $\nu_i \ne 0$. Let $j \ge k_1$. Then
$\nu_j < he^{(j-i)}(\nu_i) \le he^{(j - k_1)}(\xi_{k_1})$. In particular $\nu_{k_1} < \xi_{k_1}$.
Proposition 2.16 yields $(\nu_{k_1}, \dots, \nu_{N-1}) < \xi_{k_1}$. $\pi \in Mh^a_{k_1}(\xi_{k_1})$ yields
$\pi \in M_{k_1}(\bigcap_{j \ge k_1} Mh^a_j(\nu_j))$. Moreover for any $p < k_1 - i$,
$he^{(k_1 - i - p)}(\nu_{i+p}) \le \xi_{k_1}$ by Proposition 2.2. Lemma 2.10 yields
$\pi \in \bigcap_{k_1 > j \ge i} Mh^a_j(\nu_j)$. Therefore $\pi \in M_{k_1}(Mh^a_k(\vec\nu))$, a fortiori
$\pi \in M_k(Mh^a_k(\vec\nu))$. ∎

## Proposition 2.19

(Cf. Proposition 4.20 in [8].) Let $\vec\nu = (\nu_2, \dots, \nu_{N-1})$, $\vec\xi = (\xi_2, \dots, \xi_{N-1})$
be irreducible sequences of ordinals $< \varepsilon(\Lambda)$, and assume that $\psi^{\vec\nu}_\pi(b) < \pi$
and $\psi^{\vec\xi}_\kappa(a) < \kappa$.

Then $\beta_1 = \psi^{\vec\nu}_\pi(b) < \psi^{\vec\xi}_\kappa(a) = \alpha_1$ iff one of the following cases holds:

1. $\pi \le \psi^{\vec\xi}_\kappa(a)$.
2. $b < a$, $\psi^{\vec\nu}_\pi(b) < \kappa$ and $K(\vec\nu) \cup \{\pi, b\} \subset \mathcal{H}_a(\psi^{\vec\xi}_\kappa(a))$.
3. $b > a$ and $K(\vec\xi) \cup \{\kappa, a\} \not\subset \mathcal{H}_b(\psi^{\vec\nu}_\pi(b))$.
4. $b = a$, $\kappa < \pi$ and $\kappa \notin \mathcal{H}_b(\psi^{\vec\nu}_\pi(b))$.
5. $b = a$, $\pi = \kappa$, $K(\vec\nu) \subset \mathcal{H}_a(\psi^{\vec\xi}_\kappa(a))$, and $\vec\nu <_{lx,2} \vec\xi$.
6. $b = a$, $\pi = \kappa$, $K(\vec\xi) \not\subset \mathcal{H}_b(\psi^{\vec\nu}_\pi(b))$.

**Proof.** If case (2) holds, then $\psi^{\vec\nu}_\pi(b) \in \mathcal{H}_a(\psi^{\vec\xi}_\kappa(a)) \cap \kappa
\subset \psi^{\vec\xi}_\kappa(a)$.

If one of cases (3), (4) holds, then $K(\vec\xi) \cup \{\kappa, a\} \not\subset \mathcal{H}_a(\psi^{\vec\nu}_\pi(b))$.
On the other hand we have $K(\vec\xi) \cup \{\kappa, a\} \subset \mathcal{H}_a(\psi^{\vec\xi}_\kappa(a))$. Hence
$\psi^{\vec\nu}_\pi(b) < \psi^{\vec\xi}_\kappa(a)$.

If case (5) holds, then Proposition 2.18 yields
$Mh^a_2(\vec\nu) \prec_2 Mh^a_2(\vec\xi) \ni \psi^{\vec\xi}_\kappa(a)$. Hence
$\psi^{\vec\xi}_\kappa(a) \in M_2(Mh^a_2(\vec\nu))$. Since $K(\vec\nu) \cup \{\kappa, a\} \subset
\mathcal{H}_a(\psi^{\vec\xi}_\kappa(a))$, the set
$\{\rho < \psi^{\vec\xi}_\kappa(a) : \mathcal{H}_a(\rho) \cap \kappa \subset \rho,\ K(\vec\nu) \cup \{\kappa, a\} \subset \mathcal{H}_a(\rho)\}$
is club in $\psi^{\vec\xi}_\kappa(a)$. Therefore $\psi^{\vec\nu}_\pi(b) = \psi^{\vec\nu}_\kappa(a) < \psi^{\vec\xi}_\kappa(a)$
by (3) in Definition 2.5.3.

Finally assume case (6). Since $K(\vec\xi) \subset \mathcal{H}_a(\psi^{\vec\xi}_\kappa(a))$,
$\psi^{\vec\nu}_\pi(b) < \psi^{\vec\xi}_\kappa(a)$ holds.

Conversely assume $\psi^{\vec\nu}_\pi(b) < \psi^{\vec\xi}_\kappa(a)$ and $\psi^{\vec\xi}_\kappa(a) < \pi$.

First consider the case $b < a$. Then $K(\vec\nu) \cup \{\pi, b\} \subset \mathcal{H}_b(\psi^{\vec\nu}_\pi(b))
\subset \mathcal{H}_a(\psi^{\vec\xi}_\kappa(a))$. Hence (2) holds.

Next consider the case $b > a$. $K(\vec\xi) \cup \{\kappa, a\} \subset \mathcal{H}_b(\psi^{\vec\nu}_\pi(b))$ would
yield $\psi^{\vec\xi}_\kappa(a) \in \mathcal{H}_b(\psi^{\vec\nu}_\pi(b)) \cap \pi \subset \psi^{\vec\nu}_\pi(b)$,
a contradiction. Hence (3) holds.

Finally assume $b = a$. Consider the case $\kappa < \pi$. $\kappa \in \mathcal{H}_b(\psi^{\vec\nu}_\pi(b)) \cap \pi$
would yield $\psi^{\vec\xi}_\kappa(a) < \kappa < \psi^{\vec\nu}_\pi(b)$, a contradiction. Hence
$\kappa \notin \mathcal{H}_b(\psi^{\vec\nu}_\pi(b))$, and (4) holds. If $\pi < \kappa$, then
$\pi \in \mathcal{H}_b(\psi^{\vec\nu}_\pi(b)) \cap \kappa \subset \mathcal{H}_a(\psi^{\vec\xi}_\kappa(a)) \cap \kappa$, and
$\pi < \psi^{\vec\xi}_\kappa(a)$, a contradiction, or we should say that (1) holds. Finally let $\pi = \kappa$.
We can assume $K(\vec\xi) \subset \mathcal{H}_b(\psi^{\vec\nu}_\pi(b))$, otherwise (6) holds. If
$\vec\xi <_{lx,2} \vec\nu$, then by (5) $\psi^{\vec\xi}_\kappa(a) < \psi^{\vec\nu}_\pi(b)$ would follow. If
$K(\vec\nu) \not\subset \mathcal{H}_a(\psi^{\vec\xi}_\kappa(a))$, then by (6) again
$\psi^{\vec\xi}_\kappa(a) < \psi^{\vec\nu}_\pi(b)$ would follow. Hence
$K(\vec\nu) \subset \mathcal{H}_a(\psi^{\vec\xi}_\kappa(a))$ and $\vec\nu \le_{lx} \vec\xi$. If $\vec\nu = \vec\xi$,
then $\psi^{\vec\xi}_\kappa(a) = \psi^{\vec\nu}_\pi(b)$. Therefore (5) must be the case. ∎

Definition 2.20 is utilized to define a computable notation system in §3.

## Definition 2.20

A set $SD$ of sequences $\vec\xi = (\xi_2, \dots, \xi_{N-1})$ of ordinals $\xi_i < \varepsilon(\Lambda)$ is
defined recursively as follows.

1. $\vec 0 * (a) \in SD$ for each $a < \Lambda$.
2. (Cf. Definition 2.1.9.) Let $\vec\xi = (\xi_2, \dots, \xi_{N-1}) \in SD$, $1 \le k < N - 1$,
   $\zeta < \varepsilon(\Lambda)$ an ordinal such that $(\xi_{k+1}, \dots, \xi_{N-1}) <_{sd} \zeta$, and
   $(\xi_2, \dots, \xi_{k-1}, \xi_k, \zeta) * \vec 0 \in SD$. Then for $\zeta_k = \xi_k + \Lambda^\zeta a$ with an
   ordinal $a < \Lambda$, $(\xi_2, \dots, \xi_{k-1}) * (\zeta_k) * (\xi_{k+1}, \dots, \xi_{N-1}) \in SD$ and
   $(\xi_2, \dots, \xi_{k-1}) * (\zeta_k) * \vec 0 \in SD$.

## Proposition 2.21

Let $\vec\xi = (\xi_2, \dots, \xi_{N-1}) \in SD$.

1. $(\xi_2, \dots, \xi_i) * \vec 0 \in SD$ for each $i$ with $1 \le i < N$.
2. For $2 \le i < j < k < N$, if $\xi_i \ne 0$ and $\xi_k \ne 0$, then $\xi_j \ne 0$.
3. Let $\xi_i \ne 0$. Then $(\xi_{i+1}, \dots, \xi_{N-1}) <_{sd} te(\xi_i)$.
4. $\vec\xi$ is irreducible.

**Proof.** Let $1 \le k < N - 1$, $\zeta < \varepsilon(\Lambda)$ an ordinal such that
$(\xi_{k+1}, \dots, \xi_{N-1}) <_{sd} \zeta$, and $(\xi_2, \dots, \xi_{k-1}, \xi_k, \zeta) * \vec 0 \in SD$. Also
let $\zeta_k = \xi_k + \Lambda^\zeta a$ with an ordinal $a < \Lambda$.

2.21.1 is seen by induction on the recursive definition of $\vec\xi \in SD$.

2.21.2 is seen by induction on the recursive definition of $\vec\xi \in SD$. Suppose $\xi_i \ne 0$ for an
$i < k$. From $(\xi_2, \dots, \xi_{k-1}, \xi_k, \zeta) * \vec 0 \in SD$ and $\zeta \ne 0$, IH yields $\xi_k \ne 0$.

2.21.3 and 2.21.4. We show these by simultaneous induction on the recursive definition of
$\vec\xi \in SD$.

2.21.3. We show Proposition 2.21.3 for the sequence
$(\xi_2, \dots, \xi_{k-1}) * (\zeta_k) * (\xi_{k+1}, \dots, \xi_{N-1}) \in SD$. The proposition holds for the
sequence $\vec\xi$, and we can assume $a \ne 0$. We obtain $(\xi_{i+1}, \dots, \xi_{N-1}) <_{sd} te(\xi_i)$ for
$i > k$ if $\xi_i \ne 0$, and $(\xi_{k+1}, \dots, \xi_{N-1}) <_{sd} te(\zeta_k) = \zeta$ by the assumption. Let
$2 \le i < k$ and $\xi_i \ne 0$. We show
$(\xi_{i+1}, \dots, \xi_{k-1}) * (\zeta_k) * (\xi_{k+1}, \dots, \xi_{N-1}) <_{sd} te(\xi_i)$. It suffices to show
that $\zeta_k <_{sd} te^{(k-i)}(\xi_i)$. By IH we have $\xi_k <_{sd} te^{(k-i)}(\xi_i)$. On the other hand
we have $\xi_k \ne 0$ by $(\xi_2, \dots, \xi_{k-1}, \xi_k, \zeta) * \vec 0 \in SD$, $\zeta \ne 0$, and
Proposition 2.21.2. Moreover $(\xi_2, \dots, \xi_{k-1}, \xi_k, \zeta) * \vec 0$ is irreducible by
Proposition 2.21.4, and hence $Tl(\xi_k) \ge \Lambda^{\zeta+1}$. Therefore $te(\xi_k) > \zeta$. This means
that $\zeta_k =_{NF} \xi_k + \Lambda^\zeta a$, and $\xi_k <_{sd} te^{(k-i)}(\xi_i)$ yields
$\zeta_k <_{sd} te^{(k-i)}(\xi_i)$ by Definition 2.1.8.

2.21.4. If $(\xi_{i+1}, \dots, \xi_{N-1}) <_{sd} te(\xi_i)$ for $\xi_i \ne 0$, then
$\xi_{i+k} <_{sd} te^{(k)}(\xi_i)$ for $k > 0$, and $\xi_{i+k} + 1 \le te^{(k)}(\xi_i)$. Hence
$\Lambda_k(\xi_{i+k} + 1) \le \Lambda^{te(\xi_i)} \le Tl(\xi_i)$, and $\vec\xi$ is irreducible. ∎
