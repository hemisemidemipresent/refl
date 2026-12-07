# §4 Operator controlled derivations

> Formalized in `Refl/RS/` and `Refl/Deriv/`.

In this section, operator controlled derivations, introduced by Buchholz [6], are defined.

In this and the next sections, unless otherwise stated, $\alpha, \beta, \gamma, \dots, a, b, c, d, \dots$
range over ordinal terms in $OT \subset \mathcal{H}_\Lambda(0)$, $\xi, \zeta, \nu, \mu, \iota, \dots$ range over
ordinal terms in $E$, $\vec\xi, \vec\zeta, \vec\nu, \vec\mu, \vec\iota, \dots$ range over finite sequences over
ordinal terms in $E$, and $\pi, \kappa, \rho, \sigma, \tau, \lambda, \dots$ range over regular ordinal terms
$\mathbb{K}$, $\Omega_{\beta+1}$, $\psi^{\vec\nu}_\pi(a)$ with $\vec\nu \ne \vec 0$. $Reg$ denotes the set of regular
ordinal terms. **We write $\alpha \in \mathcal{H}_a(\beta)$ for $K_\beta(\alpha) < a$.**

## 4.1 Classes of sentences

Following Buchholz [6] we introduce a language for ramified set theory $RS$.

## Definition 4.1

$RS$-terms and their levels are inductively defined.

1. For each $\alpha \in OT \cap \mathbb{K}$, $L_\alpha$ is an $RS$-term of level $\alpha$.
2. If $\phi(x, y_1, \dots, y_n)$ is a set-theoretic formula in the language $\{\in\}$, and
   $a_1, \dots, a_n$ are $RS$-terms of levels $< \alpha$, then
   $[x \in L_\alpha : \phi^{L_\alpha}(x, a_1, \dots, a_n)]$ is an $RS$-term of level $\alpha$.

Each ordinal term $\alpha$ is denoted by the term $[x \in L_\alpha : x \text{ is an ordinal}]$, whose
level is $\alpha$.

## Definition 4.2

1. $|a|$ denotes the level of $RS$-terms $a$, and $Tm(\alpha)$ the set of $RS$-terms of level $< \alpha$.
   $Tm = Tm(\mathbb{K})$ is then the set of $RS$-terms, which are denoted by $a, b, c, d, \dots$
2. $RS$-formulas are constructed from literals $a \in b$, $a \notin b$ by propositional connectives
   $\vee, \wedge$, bounded quantifiers $\exists x \in a$, $\forall x \in a$ and unbounded quantifiers
   $\exists x$, $\forall x$. Unbounded quantifiers $\exists x, \forall x$ are denoted by
   $\exists x \in L_{\mathbb{K}}$, $\forall x \in L_{\mathbb{K}}$.
3. For $RS$-terms and $RS$-formulas $\iota$, $\mathsf{k}(\iota)$ denotes the set of ordinal terms $\alpha$ such
   that the constant $L_\alpha$ occurs in $\iota$.
4. For a set-theoretic $\Sigma_n$-formula $\psi(x_1, \dots, x_m)$ in $\{\in\}$ and
   $a_1, \dots, a_m \in Tm(\kappa)$, $\psi^{L_\kappa}(a_1, \dots, a_m)$ is a $\Sigma_n(\kappa)$-formula, where
   $n = 0, 1, 2, \dots$ and $\kappa \le \mathbb{K}$. $\Pi_n(\kappa)$-formulas are defined dually.
5. For $\theta \equiv \psi^{L_\kappa}(a_1, \dots, a_m) \in \Sigma_n(\kappa)$ and $\lambda < \kappa$,
   $\theta^{(\lambda,\kappa)} :\equiv \psi^{L_\lambda}(a_1, \dots, a_m)$.

Note that the level $|t| = \max(\{0\} \cup \mathsf{k}(t))$ for $RS$-terms $t$. In what follows we need to
consider sentences. Sentences are denoted $A, C$ possibly with indices.

The assignment of disjunctions and conjunctions to sentences is defined as in [6].

## Definition 4.3

1. For $b, a \in Tm(\mathbb{K})$ with $|b| < |a|$,
   $$(b \,\varepsilon\, a) :\equiv \begin{cases} A(b) & \text{if } a \equiv [x \in L_\alpha : A(x)] \\ b \notin L_0 & \text{if } a \equiv L_\alpha \end{cases}$$
   and $(a = b) :\equiv (\forall x \in a\,(x \in b) \wedge \forall x \in b\,(x \in a))$.
2. For $b, a \in Tm(\mathbb{K})$ and $J := Tm(|a|)$:
   $(b \in a) :\simeq \bigvee(c \,\varepsilon\, a \wedge c = b)_{c \in J}$ and
   $(b \notin a) :\simeq \bigwedge(c \not\varepsilon\, a \vee c \ne b)_{c \in J}$.
3. $(A_0 \vee A_1) :\simeq \bigvee(A_\iota)_{\iota \in J}$ and $(A_0 \wedge A_1) :\simeq \bigwedge(A_\iota)_{\iota \in J}$
   for $J := 2$.
4. For $a \in Tm(\mathbb{K}) \cup \{L_{\mathbb{K}}\}$ and $J := Tm(|a|)$:
   $\exists x \in a\, A(x) :\simeq \bigvee(b \,\varepsilon\, a \wedge A(b))_{b \in J}$ and
   $\forall x \in a\, A(x) :\simeq \bigwedge(b \not\varepsilon\, a \vee A(b))_{b \in J}$.

The rank $rk(\iota)$ of sentences or terms $\iota$ is defined as in [6].

## Definition 4.4

1. $rk(\neg A) := rk(A)$.
2. $rk(L_\alpha) = \omega\alpha$.
3. $rk([x \in L_\alpha : A(x)]) = \max\{\omega\alpha + 1, rk(A(L_0)) + 2\}$.
4. $rk(a \in b) = \max\{rk(a) + 6, rk(b) + 1\}$.
5. $rk(A_0 \vee A_1) := \max\{rk(A_0), rk(A_1)\} + 1$.
6. $rk(\exists x \in a\, A(x)) := \max\{\omega\, rk(a), rk(A(L_0)) + 2\}$ for $a \in Tm(\mathbb{K}) \cup \{L_{\mathbb{K}}\}$.
   (**[?]** extraction reads "ωrk(a)"; possibly $rk(a)$ alone. Check the PDF / [6].)

## Proposition 4.5

Let $A$ be a sentence with $A \simeq \bigvee(A_\iota)_{\iota \in J}$ or $A \simeq \bigwedge(A_\iota)_{\iota \in J}$.

1. $rk(A) < \mathbb{K} + \omega$.
2. $|A| \le rk(A) \in \{\omega|A| + i : i \in \omega\}$.
3. $\forall \iota \in J\,(rk(A_\iota) < rk(A))$.
4. $rk(A) < \lambda \Rightarrow A \in \Sigma_0(\lambda)$.

## 4.2 Operator controlled derivations

By an *operator* we mean a map $\mathcal{H} : \mathcal{P}(OT) \to \mathcal{P}(OT)$ such that

1. $\forall X \subset OT\,[X \subset \mathcal{H}(X)]$.
2. $\forall X, Y \subset OT\,[Y \subset \mathcal{H}(X) \Rightarrow \mathcal{H}(Y) \subset \mathcal{H}(X)]$.

For an operator $\mathcal{H}$ and $\Theta, \Theta_1 \subset OT$, $\mathcal{H}[\Theta](X) := \mathcal{H}(X \cup \Theta)$, and
$\mathcal{H}[\Theta][\Theta_1] := (\mathcal{H}[\Theta])[\Theta_1]$, i.e., $\mathcal{H}[\Theta][\Theta_1](X) = \mathcal{H}(X \cup \Theta \cup \Theta_1)$.
Obviously $\mathcal{H}_\alpha$ is an operator for any $\alpha$, and if $\mathcal{H}$ is an operator, then so is $\mathcal{H}[\Theta]$.

*Sequents* are finite sets of sentences, and inference rules are formulated in one-sided sequent
calculus. Let $\mathcal{H} = \mathcal{H}_\gamma$ $(\gamma \in OT)$ be an operator, $\Theta$ a finite set of $\mathbb{K}$
(**[?]** "of ordinals $\le \mathbb{K}$"?), $\Gamma$ a sequent, $a \in OT$ and $b \in OT \cap (\mathbb{K} + \omega)$.

We define a relation $(\mathcal{H}_\gamma, \Theta) \vdash^a_b \Gamma$, which is read "there exists an infinitary
derivation of $\Gamma$ which is $\Theta$-controlled by $\mathcal{H}_\gamma$, and whose height is at most $a$ and
its cut rank is less than $b$". $\kappa, \lambda, \sigma, \tau, \pi$ range over regular ordinal terms.

## Definition 4.6

$(\mathcal{H}_\gamma, \Theta) \vdash^a_b \Gamma$ holds if
$$\mathsf{k}(\Gamma) \cup \{a\} \subset \mathcal{H}_\gamma[\Theta] \tag{5}$$
and one of the following cases holds:

- $(\bigvee)$ $A \simeq \bigvee\{A_\iota : \iota \in J\}$, $A \in \Gamma$ and there exist $\iota \in J$ and
  $a(\iota) < a$ such that
  $$|\iota| < a \tag{6}$$
  and $(\mathcal{H}_\gamma, \Theta) \vdash^{a(\iota)}_b \Gamma, A_\iota$.
- $(\bigwedge)$ $A \simeq \bigwedge\{A_\iota : \iota \in J\}$, $A \in \Gamma$ and for every $\iota \in J$ there exists
  an $a(\iota) < a$ such that $(\mathcal{H}_\gamma, \Theta \cup \mathsf{k}(\iota)) \vdash^{a(\iota)}_b \Gamma, A_\iota$.
- $(cut)$ There exist $a_0 < a$ and $C$ such that $rk(C) < b$ and
  $(\mathcal{H}_\gamma, \Theta) \vdash^{a_0}_b \Gamma, \neg C$ and $(\mathcal{H}_\gamma, \Theta) \vdash^{a_0}_b C, \Gamma$.
- $(\Omega \in M_2)$ There exist ordinals $a_\ell$, $a_r(\alpha)$ and a sentence $C \in \Pi_2(\Omega)$ such that
  $\sup\{a_\ell + 1, a_r(\alpha) + 1 : \alpha < \Omega\} \le a$, $b \ge \Omega$,
  $(\mathcal{H}_\gamma, \Theta) \vdash^{a_\ell}_b \Gamma, C$ and
  $(\mathcal{H}_\gamma, \Theta \cup \{\omega\alpha\}) \vdash^{a_r(\alpha)}_b \neg C^{(\alpha,\Omega)}, \Gamma$ for any $\alpha < \Omega$.
- $(rfl(\pi, k, \vec\xi, \vec\nu))$ There exist a Mahlo ordinal $\mathbb{K} \ge \pi \in \mathcal{H}_\gamma[\Theta] \cap (b + 1)$,
  an integer $2 \le k \le N$ and sequences $\vec\nu = (\nu_2, \dots, \nu_{N-1})$,
  $\vec\xi = (\xi_2, \dots, \xi_{N-1}) \in SD$ of ordinals $\nu_i, \xi_i \in E$, ordinals $a_\ell$, $a_r(\rho)$,
  $a_0$, and a finite set $\Delta$ of $\Sigma_k(\pi)$-sentences enjoying the following conditions.
  When $\pi = \mathbb{K}$, $k = N$ and $\vec\nu = \vec 0$ with $lh(\vec\nu) = N - 1$ hold. Also let $\vec\xi = \vec 0$
  in this case. When $\pi < \mathbb{K}$, $\xi_k \ne 0$ with $k < N$, $\vec 0 \ne \vec\xi$, and
  $\forall i\,(\xi_i \le_{sp} m_i(\pi))$.
  1. When $\pi < \mathbb{K}$, cf. Definition 2.1.9,
     $$\forall i < k\,(\nu_i = \xi_i) \;\&\; (\nu_k, \dots, \nu_{N-1}) <_{sd} \xi_k \;\&\; K(\vec\nu) \cup K(\vec\xi) \subset \mathcal{H}_\gamma[\Theta] \tag{7}$$
     and
     $$\forall \mu \in \vec\nu \cup \vec\xi \cup \vec m(\pi)\,(K(\mu) \subset \mathcal{H}_{\max K(\mu)}[\Theta]) \tag{8}$$
     cf. (4).
  2. For each $\delta \in \Delta$, $(\mathcal{H}_\gamma, \Theta) \vdash^{a_\ell}_b \Gamma, \neg\delta$.
  3. $H(\vec\nu, \pi, \gamma, \Theta)$ denotes the *resolvent class* for $\vec\nu, \pi, \gamma$ and $\Theta$, defined as follows:
     $$C(\pi, \gamma, \Theta) := \{\rho < \pi : \mathcal{H}_\gamma(\rho) \cap \pi \subset \rho \;\&\; \Theta \cap \pi \subset \rho\} \tag{9}$$
     $$\rho \in H(\vec\nu, \pi, \gamma, \Theta) :\Leftrightarrow \forall i\,(\nu_i \le_{sp} m_i(\rho) \wedge K(m_i(\rho)) \subset \mathcal{H}_{\max K(m_i(\rho))}(\rho))$$
     for $\rho \in Reg \cap C(\pi, \gamma, \Theta)$.
     Then for each $\rho \in H(\vec\nu, \pi, \gamma, \Theta)$,
     $(\mathcal{H}_\gamma, \Theta \cup \{\rho\}) \vdash^{a_r(\rho)}_b \Gamma, \Delta^{(\rho,\pi)}$.
  4. $$\sup\{a_\ell, a_r(\rho) : \rho \in H(\vec\nu, \pi, \gamma, \Theta)\} \le a_0 \in \mathcal{H}_\gamma[\Theta] \cap a \tag{10}$$

In the inference rule $(rfl(\pi, k, \vec\xi, \vec\nu))$ for $\pi = \psi^{\vec\xi}_\sigma(c) < \mathbb{K}$, we have
$\pi \in Mh^c_2(\vec\xi)$. In particular, $\pi \in \bigcap_{i<k} Mh^c_i(\xi_i) \cap Mh^c_k(\xi_k)$. Also we are
assuming $(\nu_k, \dots, \nu_{N-1}) <_{sd} \xi_k$, a fortiori $(\nu_k, \dots, \nu_{N-1}) < \xi_k$. Since
$\pi \in \bigcap_{i<k} Mh^c_i(\nu_i)$ is a $\Pi_k$-sentence holding on $L_\pi$, we obtain
$\pi \in M_k(Mh^c_2(\vec\nu))$. Thus the reflection rule $(rfl(\pi, k, \vec\nu))$ says that $\pi$ is
$\Pi_k$-reflecting on the class $H(\vec\nu, \pi, \gamma, \gamma_0, \Theta)$ (**[?]** extra argument; see
`ERRATA.md` #5) for the club subset $C(\pi, \gamma, \Theta)$ of $\pi$, cf. Proposition 2.13. On the other
side we see $\rho \in Mh^a_2(\vec\nu)$ from Proposition 2.9 if $\forall i\,(\nu_i \le m_i(\rho))$ for
$\rho \in Mh^a_2(\vec m(\rho))$.

We state some lemmas for operator controlled derivations. These can be shown as in [6]. In what
follows by an operator $\mathcal{H}$ we mean an $\mathcal{H}_\gamma$ for an ordinal $\gamma$.

## Lemma 4.7

Let $(\mathcal{H}_\gamma, \Theta) \vdash^a_b \Gamma$.

1. $(\mathcal{H}_{\gamma'}, \Theta \cup \Theta_0) \vdash^{a'}_{b'} \Gamma, \Delta$ for any $\gamma' \ge \gamma$, any $\Theta_0$,
   and any $a' \ge a$, $b' \ge b$ such that $\mathsf{k}(\Delta) \cup \{a'\} \subset \mathcal{H}_{\gamma'}[\Theta \cup \Theta_0]$.
2. Assume $\Theta_1 \cup \{c\} = \Theta$, $c \in \mathcal{H}_\gamma[\Theta_1]$. Then $(\mathcal{H}_\gamma, \Theta_1) \vdash^a_b \Gamma$.

## Lemma 4.8 (Tautology)

$(\mathcal{H}, \mathsf{k}(\Gamma \cup \{A\})) \vdash^{2rk(A)}_0 \Gamma, \neg A, A$.

## Lemma 4.9 (Inversion)

Let $A \simeq \bigwedge(A_\iota)_{\iota \in J}$, and $(\mathcal{H}, \Theta) \vdash^a_b \Gamma$ with $A \in \Gamma$. Then for any
$\iota \in J$, $(\mathcal{H}, \Theta \cup \mathsf{k}(\iota)) \vdash^a_b \Gamma, A_\iota$ holds.

## Lemma 4.10 (Boundedness)

Suppose $(\mathcal{H}, \Theta) \vdash^a_c \Gamma, C$ for a $C \in \Sigma_1(\lambda)$, and $a \le b \in \mathcal{H} \cap \lambda$.
Then $(\mathcal{H}, \Theta) \vdash^a_c \Gamma, C^{(b,\lambda)}$.

## Lemma 4.11 (Persistency)

Suppose $(\mathcal{H}, \Theta) \vdash^a_c \Gamma, C^{(b,\lambda)}$ for a $C \in \Sigma_1(\lambda)$ and
"$a\ b < \lambda \in \mathcal{H}[\Theta]$" (**[?]** garbled; see `ERRATA.md` #3).
Then $(\mathcal{H}, \Theta) \vdash^a_c \Gamma, C$.

## Lemma 4.12 (Predicative Cut-elimination)

Suppose $(\mathcal{H}, \Theta) \vdash^b_{c + \omega^a} \Gamma$, $a \in \mathcal{H}[\Theta]$ and
$]c, c + \omega^a] \cap Reg = \emptyset$. Then $(\mathcal{H}, \Theta) \vdash^{\varphi a b}_c \Gamma$.

## Lemma 4.13 (Embedding of Axioms)

For each axiom $A$ in $\mathsf{KP\Pi}_N$, there is an $m < \omega$ such that for any operator
$\mathcal{H} = \mathcal{H}_\gamma$, $(\mathcal{H}, \emptyset) \vdash^{\mathbb{K} \cdot 2}_{\mathbb{K} + m} A$ holds.

**Proof.** The axiom $\neg A, \exists z\, A^{(z)}$ for $\Pi_N$-reflection follows from $A, \neg A$ and
$\exists z\, A^{(z)}, \neg A^{(\rho)}$ for regular ordinals $\rho < \mathbb{K}$ by an inference
$(rfl(\mathbb{K}, N, \vec 0, \vec 0))$. ∎

## Lemma 4.14 (Embedding)

If $\mathsf{KP\Pi}_N \vdash \Gamma$ for sets $\Gamma$ of sentences, there are $m, k < \omega$ such that for any
operator $\mathcal{H} = \mathcal{H}_\gamma$, $(\mathcal{H}, \emptyset) \vdash^{\mathbb{K} \cdot 2 + k}_{\mathbb{K} + m} \Gamma$ holds.
