# §5 Lowering and eliminating higher Mahlo operations

> Formalized in `Refl/CutElim/`. Lemma 5.1 → `Lowering.lean`, Lemma 5.2 → `Collapsing.lean`,
> proof of Theorem 1.1 → `Main.lean`.

In this section, inferences $(rfl(\mathbb{K}, N, \vec 0, \vec 0))$ for $\Pi_N$-reflecting ordinals
$\mathbb{K}$ are eliminated from operator controlled derivations of $\Sigma_1$-sentences $\varphi^{L_\Omega}$
over $\Omega$. $\alpha \# \beta$ denotes the natural (commutative) sum of ordinal terms $\alpha, \beta$.

## Lemma 5.1

For a Mahlo term $\pi \in OT$, $\vec\xi \in SD$ denotes a sequence with $lh(\vec\xi) = N - 2$, and
$2 \le k \le N - 1$ an integer for which the following hold: When $\pi = \mathbb{K}$, let $\vec\xi = \vec 0$
and $k = N - 1$. Otherwise $\vec\xi = (\xi_2, \dots, \xi_{k+1}) * \vec 0$ with $\xi_{k+1} \ne 0$ such that
$\forall i \le k + 1\,(\xi_i \le_{sp} m_i(\pi))$.

For ordinal terms $\gamma, a \in OT$ define a sequence $\vec\zeta(a) := (\zeta_2(a), \dots, \zeta_k(a)) * \vec 0$
with $lh(\vec\zeta(a)) = N - 2$ as follows. $\vec\zeta(a) = \vec 0 * (\gamma + a)$ when $\pi = \mathbb{K}$.
Otherwise $\zeta_k(a) = \xi_k + \Lambda^{\xi_{k+1}}(\gamma + a)$ and $\zeta_i(a) = \xi_i$ for $i < k$.

Let $\kappa \in H(\vec\zeta(a), \pi, \gamma, \Theta)$ for a finite set $\Theta \subset OT$.

Now suppose $(\mathcal{H}_\gamma, \Theta) \vdash^a_\pi \Gamma$ where $\{\gamma, \pi\} \cup K(\vec\xi) \subset \mathcal{H}_\gamma[\Theta]$,
$\Theta \subset \pi$, $\forall i\,(K(\xi_i) \subset \mathcal{H}_{\max K(\xi_i)}[\Theta])$, and $\Gamma \subset \Pi_{k+1}(\pi)$.

Let $\gamma(a, b) = \gamma \# a \# b$, $\beta(a, b) = \psi_\pi(\gamma(a, b))$, and $c > \gamma(a, \kappa)$. Then:
$$(\mathcal{H}_c, \Theta \cup \{\kappa\}) \vdash^{\beta(a,\kappa)}_\kappa \Gamma^{(\kappa,\pi)} \tag{11}$$

**Proof** by induction on $a$. Let $\kappa \in H(\vec\zeta(a), \pi, \gamma, \Theta)$. We see
$\vec\zeta(a) \in SD$, and from (5) and $\Theta \subset \kappa$ that
$$\mathsf{k}(\Gamma) \cap \pi \subset \mathcal{H}_\gamma(\kappa) \cap \pi \subset \kappa \tag{12}$$

For any $a \in \mathcal{H}_\gamma[\Theta]$, we obtain $\{\gamma, \pi, a, \kappa\} \subset \mathcal{H}_\gamma(\pi)$ by
$\Theta \cup \{\kappa\} \subset \pi$. Hence for $\gamma(a, \kappa) = \gamma \# a \# \kappa$,
$\{\gamma(a, \kappa), \pi\} \subset \mathcal{H}_\gamma(\pi)$, and
$\{\gamma(a, \kappa), \pi\} \subset \mathcal{H}_{\gamma(a,\kappa)}(\beta(a, \kappa))$ by the definition (3).
Therefore $\kappa \in \mathcal{H}_{\gamma(a,\kappa)}(\beta(a, \kappa)) \cap \pi \subset \beta(a, \kappa)$ by
Proposition 2.6, and $\Theta \subset \beta(a, \kappa) < \pi$. Thus we obtain
$$\{a_0, a_1\} \subset \mathcal{H}_\gamma[\Theta \cup \Theta_0] \,\&\, a_0 < a_1 \,\&\, \Theta_0 \subset \kappa \Rightarrow \beta(a_0, \kappa) < \beta(a_1, \kappa).$$

**Case 1.** The last inference is a $(rfl(\pi, k + 1, \vec\xi, \vec\nu))$.

We have $a_\ell \in \mathcal{H}_\gamma[\Theta] \cap a$, $a_r(\rho) \in \mathcal{H}_\gamma[\Theta \cup \{\rho\}] \cap a$, and a finite
set $\Delta$ of $\Sigma_{k+1}(\pi)$-sentences. For each $\delta \in \Delta$
$$(\mathcal{H}_\gamma, \Theta) \vdash^{a_\ell}_\pi \Gamma, \neg\delta \tag{13}$$
and for each $\rho \in H(\vec\nu, \pi, \gamma, \Theta)$
$$(\mathcal{H}_\gamma, \Theta \cup \{\rho\}) \vdash^{a_r(\rho)}_\pi \Gamma, \Delta^{(\rho,\pi)} \tag{14}$$

When $\pi < \mathbb{K}$, $\vec\nu = (\nu_2, \dots, \nu_{N-1}) \in SD$ is a sequence such that
$\forall i < k + 1\,(\nu_i = \xi_i)$, $(\nu_{k+1}, \dots, \nu_{N-1}) <_{sd} \xi_{k+1}$,
$K(\vec\nu) \cup K(\vec\xi) \subset \mathcal{H}_\gamma[\Theta]$, and
$\forall i\,(K(\nu_i) \subset \mathcal{H}_{\max K(\nu_i)}[\Theta])$, cf. (7) and (8).

Let $\Gamma_0 = \Gamma \cap \Sigma_k(\pi)$ and
$\{\forall x \in L_\pi\, \theta_i(x) : i = 1, \dots, n\}$ $(n \ge 0)$ $= \Gamma \setminus \Gamma_0$ for
$\Sigma_k(\pi)$-formulas $\theta_i(x)$. Fix $\vec d = \{d_1, \dots, d_n\} \subset Tm(\kappa)$ arbitrarily. Put
$\mathsf{k}(\vec d) = \bigcup\{\mathsf{k}(d_i) : i = 1, \dots, n\}$ and $\Gamma(\vec d) = \Gamma_0 \cup \{\theta_i(d_i) : i = 1, \dots, n\}$.

By Inversion lemma 4.9 from (13) we obtain for each $\delta \in \Delta$
$$(\mathcal{H}_\gamma, \Theta \cup \mathsf{k}(\vec d)) \vdash^{a_\ell}_\pi \Gamma(\vec d), \neg\delta \tag{15}$$

Let $\rho \in C(\kappa, c, \Theta \cup \{\kappa\} \cup \mathsf{k}(\vec d))$. We see $\rho < \kappa$, and
$\mathsf{k}(\vec d) < \rho$ from $\mathsf{k}(\vec d) < \kappa$. By
$\Theta \cap \pi \subset \mathcal{H}_\gamma(\kappa) \cap \pi \subset \kappa$ and $\gamma \le c$ we obtain
$C(\kappa, c, \Theta \cup \{\kappa\} \cup \mathsf{k}(\vec d)) \subset C(\pi, \gamma, \Theta)$. Namely, cf. (9)
$$\rho \in H(\vec\nu, \kappa, c, \Theta \cup \{\kappa\} \cup \mathsf{k}(\vec d)) \Rightarrow \rho \in H(\vec\nu, \pi, \gamma, \Theta) \tag{16}$$

For each $\rho \in H(\vec\nu, \kappa, c, \Theta \cup \{\kappa\} \cup \mathsf{k}(\vec d))$, IH with (14) and (16) yields
for $c > \gamma(a_r(\rho), \kappa)$ and $\kappa \in H(\vec\zeta(a_r(\rho)), \pi, \gamma, \Theta \cup \{\rho\})$
$$(\mathcal{H}_c, \Theta \cup \{\rho, \kappa\}) \vdash^{\beta(a_r(\rho), \kappa)}_\kappa \Gamma^{(\kappa,\pi)}, \Delta^{(\rho,\pi)} \tag{17}$$

Let $\rho \in M_\ell := \{\rho \in Reg : \forall i\,(\zeta_i(a_\ell) \le_{sp} m_i(\rho))\} \cap
H(\vec\nu, \kappa, c, \Theta \cup \{\kappa\} \cup \mathsf{k}(\vec d))$. Then
$M_\ell \subset H(\vec\zeta(a_\ell), \pi, \gamma, \Theta \cup \mathsf{k}(\vec d))$ and $\Theta \cup \mathsf{k}(\vec d) \subset \rho$.
For each $\delta \in \Delta$, IH with (15) yields for $c > \gamma(a_\ell, \rho)$
$$(\mathcal{H}_c, \Theta \cup \mathsf{k}(\vec d) \cup \{\rho\}) \vdash^{\beta(a_\ell, \rho)}_\rho \Gamma(\vec d)^{(\rho,\pi)}, \neg\delta^{(\rho,\pi)} \tag{18}$$

From (17) and (18) by several (cut)'s of $\delta^{(\rho,\pi)}$ with $rk(\delta^{(\rho,\pi)}) < \kappa$ we obtain for
$a(\rho) = \max\{a_\ell, a_r(\rho)\}$ and some $p < \omega$
$$\{(\mathcal{H}_c, \Theta \cup \mathsf{k}(\vec d) \cup \{\kappa, \rho\}) \vdash^{\beta(a(\rho), \kappa) + p}_\kappa \Gamma(\vec d)^{(\rho,\pi)}, \Gamma^{(\kappa,\pi)} : \rho \in M_\ell\} \tag{19}$$

On the other hand we have by Tautology lemma 4.8 for each $\theta(\vec d)^{(\kappa,\pi)} \in \Gamma(\vec d)^{(\kappa,\pi)}$
$$(\mathcal{H}_\gamma, \Theta \cup \mathsf{k}(\vec d) \cup \{\kappa\}) \vdash^{2rk(\theta(\vec d)^{(\kappa,\pi)})}_0 \Gamma(\vec d)^{(\kappa,\pi)}, \neg\theta(\vec d)^{(\kappa,\pi)} \tag{20}$$
where $2rk(\theta(\vec d)^{(\kappa,\pi)}) \le \kappa + p$ for some $p < \omega$.

Moreover we have $\sup\{2rk(\theta(\vec d)^{(\kappa,\pi)}), \beta(a(\rho), \kappa) + p : \rho \in M_\ell\} \le \beta(a_0, \kappa) + p
\in \mathcal{H}_\gamma[\Theta \cup \{\kappa\}]$, where $\sup\{a_\ell, a_r(\rho) : \rho \in H(\vec\nu, \pi, \gamma, \Theta)\} \le a_0 < a$ by (10).

Now let $\vec\mu = (\mu_2, \dots, \mu_{N-1}) = \max\{\vec\zeta(a_\ell), \vec\nu\}$ with $\mu_i = \max\{\zeta_i(a_\ell), \nu_i\}$.
Since $\nu_i = \xi_i \le_{pt} \zeta_i(a_\ell)$ for $i < k + 1$, we obtain
$\mu_i = \zeta_i(a_\ell)$ for $i \le k$ and $\mu_i = \nu_i$ for $i > k$. We see that
$M_\ell = H(\vec\mu, \kappa, c, \Theta \cup \{\kappa\} \cup \mathsf{k}(\vec d))$. Moreover we have
$\forall i < k\,(\mu_i = \xi_i = \zeta_i(a))$ and
$(\mu_k, \dots, \mu_{N-1}) = (\zeta_k(a_\ell)) * (\nu_{k+1}, \dots, \nu_{N-1}) <_{sd} \zeta_k(a)$. Also
$\forall i\,(K(\zeta_i(a)) \subset \mathcal{H}_{\max K(\zeta_i(a))}[\Theta])$ and
$\forall i\,(K(\mu_i) \subset \mathcal{H}_{\max K(\mu_i)}[\Theta])$. For $\neg\Gamma(\vec d)^{(\kappa,\pi)} \subset \Pi_k(\kappa)$, by an
inference rule $(rfl(\kappa, k, \vec\zeta(a), \vec\mu))$ with its resolvent class $M_\ell$, we conclude from
(20) and (19) that
$(\mathcal{H}_c, \Theta \cup \{\kappa\} \cup \mathsf{k}(\vec d)) \vdash^{\beta(a_0,\kappa)+p+1}_\kappa \Gamma(\vec d)^{(\kappa,\pi)}, \Gamma^{(\kappa,\pi)}$.
Since $\vec d \subset Tm(\kappa)$ is arbitrary, several $(\bigwedge)$'s yield (11).

**Case 2.** The last inference is a $(rfl(\pi, j, \vec\xi, \vec\nu))$ for a $j < k + 1$. We have
$(\mathcal{H}_\gamma, \Theta) \vdash^{a_\ell}_\pi \Gamma, \neg\delta$ for each $\delta \in \Delta \subset \Sigma_j(\pi)$ with
$a_\ell \in \mathcal{H}_\gamma[\Theta] \cap a$, and $(\mathcal{H}_\gamma, \Theta \cup \{\rho\}) \vdash^{a_r(\rho)}_\pi \Gamma, \Delta^{(\rho,\pi)}$
for each $\rho \in H(\vec\nu, \pi, \gamma, \Theta)$ with $a_r(\rho) \in \mathcal{H}_\gamma[\Theta \cup \{\rho\}] \cap a$.
$\vec\nu \in SD$ is a sequence such that $\forall i < j\,(\nu_i = \xi_i)$ and $(\nu_j, \dots, \nu_{N-1}) <_{sd} \xi_j$.

We see that the resolvent class $H(\vec\nu, \kappa, c_1, \Theta \cup \{\kappa\})$ (**[?]** $c_1$; see `ERRATA.md` #4)
is a subclass of $H(\vec\nu, \pi, \gamma, \Theta)$. By IH we have
$(\mathcal{H}_c, \Theta \cup \{\kappa\}) \vdash^{\beta(a_\ell,\kappa)}_\kappa \Gamma^{(\kappa,\pi)}, \neg\delta^{(\kappa,\pi)}$ for each
$\delta \in \Delta$, and $(\mathcal{H}_c, \Theta \cup \{\kappa, \rho\}) \vdash^{\beta(a_r(\rho),\kappa)}_\kappa \Gamma^{(\kappa,\pi)}, \Delta^{(\rho,\pi)}$
for each $\rho \in H(\vec\nu, \kappa, c, \Theta \cup \{\kappa\})$ with $\Delta^{(\rho,\pi)} = (\Delta^{(\kappa,\pi)})^{(\rho,\kappa)}$.
We claim that $\forall i \le j\,(\xi_j \le_{sp} m_i(\kappa))$ (**[?]** presumably $\xi_i$). Consider the case
$i = j = k$. Then $\xi_k \le_{sp} m_k(\pi)$ and $\zeta_k(a) \le_{sp} m_k(\kappa)$ with $\xi_k <_{pt} \zeta_k(a)$.
We obtain $\xi_k \le_{sp} m_k(\kappa)$. Hence by an inference rule $(rfl(\kappa, j, \vec\xi(j), \vec\nu))$ for the
sequence $\vec\xi(j) = (\xi_2, \dots, \xi_j) * \vec 0 \in SD$, cf. Proposition 2.21.1, we obtain (11).

**Case 3.** The last inference is a $(rfl(\sigma, j, \vec\mu, \vec\nu))$ for a $\sigma < \pi$. We have
$(\mathcal{H}_\gamma, \Theta) \vdash^{a_\ell}_\pi \Gamma, \neg\delta$ for each $\delta \in \Delta \subset \Sigma_j(\sigma)$, and
$(\mathcal{H}_\gamma, \Theta \cup \{\rho\}) \vdash^{a_r(\rho)}_\pi \Gamma, \Delta^{(\rho,\sigma)}$ for each
$\rho \in H(\vec\nu, \sigma, \gamma, \Theta)$. We obtain $\sigma < \kappa$ by (12) for $\sigma \in \mathcal{H}_\gamma[\Theta]$.
Hence $\Delta \subset \Sigma^1_0(\sigma) \subset \Sigma_0(\kappa)$ and $\delta^{(\kappa,\pi)} \equiv \delta$ for any $\delta \in \Delta$.
Let $H(\vec\nu, \sigma, c, \Theta \cup \{\kappa\})$ be the resolvent class for $\sigma, \vec\nu, c$ and
$\Theta \cup \{\kappa\}$. Then $H(\vec\nu, \sigma, c, \Theta \cup \{\kappa\}) \subset H(\vec\nu, \sigma, \gamma, \Theta)$.

From IH we have $(\mathcal{H}_c, \Theta \cup \{\kappa\}) \vdash^{\beta(a_\ell,\kappa)}_\kappa \Gamma^{(\kappa,\pi)}, \neg\delta$ for each
$\delta \in \Delta$, and $(\mathcal{H}_c, \Theta \cup \{\kappa, \rho\}) \vdash^{\beta(a_r(\rho),\kappa)}_\kappa \Gamma^{(\kappa,\pi)}, \Delta^{(\rho,\sigma)}$
for each $\rho \in H(\vec\nu, \sigma, c, \Theta \cup \{\kappa\})$. We obtain (11) by an inference rule
$(rfl(\sigma, j, \vec\mu, \vec\nu))$ with the resolvent class $H(\vec\nu, \sigma, c, \Theta \cup \{\kappa\})$.

**Case 4.** The last inference $(\bigwedge)$ introduces a $\Pi_{k+1}(\pi)$-sentence
$(\forall x \in L_\pi\, \theta(x)) \in \Gamma$. We have
$(\mathcal{H}_\gamma, \Theta \cup \mathsf{k}(d)) \vdash^{a(d)}_\pi \Gamma, \theta(d)$ for each $d \in Tm(\pi)$. For each
$d \in Tm(\kappa)$, IH with $\mathsf{k}(d) < \kappa$ yields
$(\mathcal{H}_c, \Theta \cup \{\kappa\} \cup \mathsf{k}(d)) \vdash^{\beta(a(d),\kappa)}_\kappa \Gamma^{(\kappa,\pi)}, \theta(d)^{(\kappa,\pi)}$.
$(\bigwedge)$ yields (11) for $\forall x \in L_\kappa\, \theta(x)^{(\kappa,\pi)} \equiv (\forall x \in L_\pi\, \theta(x))^{(\kappa,\pi)} \in \Gamma^{(\kappa,\pi)}$.

**Case 5.** The last inference $(\bigwedge)$ introduces a $\Sigma_0(\pi)$-sentence $(\forall x \in c\, \theta(x)) \in \Gamma$
for a $c \in Tm(\pi)$. We have $(\mathcal{H}_\gamma, \Theta \cup \mathsf{k}(d)) \vdash^{a(d)}_\pi \Gamma, \theta(d)$ for each
$d \in Tm(|c|)$. Then $|d| < |c| < \kappa$ by (12). IH yields
$(\mathcal{H}_c, \Theta \cup \{\kappa\} \cup \mathsf{k}(d)) \vdash^{\beta(a(d),\kappa)}_\kappa \Gamma^{(\kappa,\pi)}, \theta(d)$, and we obtain
(11) by an inference $(\bigwedge)$.

**Case 6.** The last inference $(\bigvee)$ introduces a $\Sigma_k(\pi)$-sentence $(\exists x \in L_\pi\, \theta(x)) \in \Gamma$.
We have $(\mathcal{H}_\gamma, \Theta) \vdash^{a_0}_\pi \Gamma, \theta(d)$ for a $d \in Tm(\pi)$. Without loss of generality
we can assume $\mathsf{k}(d) \subset \mathsf{k}(\theta(d))$. Then $|d| < \kappa$ from (12), and $d \in Tm(\kappa)$. Also
$|d| < \kappa < \beta(a, \kappa)$ for (6). IH yields with
$(\exists x \in L_\pi\, \theta(x))^{(\kappa,\pi)} \equiv (\exists x \in L_\kappa\, \theta(x)^{(\kappa,\pi)}) \in \Gamma^{(\kappa,\pi)}$,
$(\mathcal{H}_c, \Theta \cup \{\kappa\}) \vdash^{\beta(a_0,\kappa)}_\kappa \Gamma^{(\kappa,\pi)}, \theta(d)^{(\kappa,\pi)}$, and we obtain (11) by
an inference $(\bigvee)$.

**Case 7.** The last inference is a (cut). We have $(\mathcal{H}_\gamma, \Theta) \vdash^{a_0}_\pi \Gamma, \neg C$ and
$(\mathcal{H}_\gamma, \Theta) \vdash^{a_0}_\pi C, \Gamma$ for $a_0 < a$ with $rk(C) < \pi$. Then $C \in \Sigma_0(\pi)$ by
Proposition 4.5.4. On the other side $\mathsf{k}(C) \subset \pi$ holds by Proposition 4.5.2. Then
$\mathsf{k}(C) \subset \kappa$ by (12). Hence $C^{(\kappa,\pi)} \equiv C$ and $rk(C^{(\kappa,\pi)}) < \kappa$ again by
Proposition 4.5.2. IH yields $(\mathcal{H}_c, \Theta \cup \{\kappa\}) \vdash^{\beta(a_0,\kappa)}_\kappa \Gamma^{(\kappa,\pi)}, \neg C^{(\kappa,\pi)}$
and $(\mathcal{H}_c, \Theta \cup \{\kappa\}) \vdash^{\beta(a_0,\kappa)}_\kappa C^{(\kappa,\pi)}, \Gamma^{(\kappa,\pi)}$. Hence by a (cut) we
obtain (11).

**Case 8.** The last inference is an $(\Omega \in M_2)$. We have $(\mathcal{H}_\gamma, \Theta) \vdash^{a_\ell}_\pi \Gamma, C$ and
$(\mathcal{H}_\gamma, \Theta \cup \{\omega\alpha\}) \vdash^{a_r(\alpha)}_\pi \neg C^{(\alpha,\Omega)}, \Gamma$ for each $\alpha < \Omega$
with $\sup\{a_\ell + 1, a_r(\alpha) + 1 : \alpha < \Omega\} \le a$ and $C \in \Pi_2(\Omega)$.

We obtain $\omega\alpha < \kappa$ for $\alpha < \Omega$. IH with $C^{(\kappa,\pi)} \equiv C$ yields for each
$\alpha < \Omega$, $(\mathcal{H}_c, \Theta \cup \{\kappa, \omega\alpha\}) \vdash^{\beta(a_r(\alpha),\kappa)}_\kappa \neg C^{(\alpha,\Omega)}, \Gamma^{(\kappa,\pi)}$,
and $(\mathcal{H}_c, \Theta \cup \{\kappa\}) \vdash^{\beta(a_\ell,\kappa)}_\kappa \Gamma^{(\kappa,\pi)}, C$. An $(\Omega \in M_2)$ yields (11).

All other cases are seen easily from IH. ∎

## Lemma 5.2

Let $\lambda \le \pi$ be a regular ordinal term such that
$\forall i\,(K(m_i(\pi)) \subset \mathcal{H}_{\max K(m_i(\pi))}[\Theta])$, and $\Gamma \subset \Sigma_1(\lambda)$.

Suppose for an ordinal term $a \in OT$
$$(\mathcal{H}_\gamma, \Theta) \vdash^a_\pi \Gamma$$
where $\{\gamma, \lambda, \pi\} \subset \mathcal{H}_\gamma[\Theta]$. Assume
$$\forall \rho \in [\lambda, \pi]\,\forall d\,[\Theta \subset \psi_\rho(\gamma \# d)] \tag{21}$$
Let $\hat a = \gamma \# \omega^{\pi + a + 1}$ and $\beta = \psi_\lambda(\hat a)$. Then
$$(\mathcal{H}_{\hat a + 1}, \Theta) \vdash^\beta_\beta \Gamma \tag{22}$$

**Proof** by main induction on $\pi$ with subsidiary induction on $a$. We can assume $a > 0$.

We see that $\Theta \subset \beta = \psi_\lambda(\hat a)$ from (21). Hence
$a_0 \in \mathcal{H}_\gamma[\Theta] \cap a \Rightarrow \psi_\lambda(\widehat{a_0}) < \psi_\lambda(\hat a)$.

Let $\vec\xi \in SD$ be a sequence of ordinals and $k$ a number for which the following hold: If
$\pi = \mathbb{K}$, then let $\vec\xi = \vec 0$ with $lh(\vec\xi) = N - 1$ and $k = N - 1$. Let $\pi < \mathbb{K}$.
If $\vec m(\pi) \ne \vec 0$, then $K(\vec\xi) \subset \mathcal{H}_\gamma[\Theta]$, $\vec\xi \le \vec m(\pi)$ and
$k = \max\{k \le N - 2 : \xi_{k+1} > 0\}$. Otherwise let $\vec\xi = \vec 0$ and $k = 1$. By the assumption
(21), and (5) we obtain
$$\forall \rho \in [\lambda, \pi]\,\forall b \in K(\vec\xi)\,\forall d\,[\mathsf{k}(\Gamma) \cup \{\gamma, \lambda, a, \pi, b\} \subset \mathcal{H}_\gamma(\psi_\rho(\gamma \# d))] \tag{23}$$

**Case 1.** $k \ge 2$.

Let $\vec\xi = \vec m(\pi)$, and $\vec\zeta(a) := (\zeta_2(a), \dots, \zeta_k(a)) * \vec 0$ the sequence defined as in
Lemma 5.1 from $\gamma, a$: $\vec\zeta(a) = \vec 0 * (\gamma + a)$ when $\pi = \mathbb{K}$, otherwise
$\zeta_k(a) = \xi_k + \Lambda^{\xi_{k+1}}(\gamma + a)$ and $\zeta_i(a) = \xi_i$ for $i < k$. Also let
$\gamma(a, b) = \gamma \# a \# b$ and $\beta(a, b) = \psi_\pi \gamma(a, b)$.

Let $\kappa := \psi^{\vec\zeta(a)}_\pi(\gamma(a, 0))$. By the assumption (21) we have $\Theta \subset \psi_\pi(\gamma \# a)$.
On the other hand we have $\psi_\pi(\gamma \# a) = \psi_\pi(\gamma(a, 0)) \le \kappa$, and $\Theta \subset \kappa$.
$\pi \in \mathcal{H}_\gamma[\Theta]$ with $\Theta \subset \pi$ yields
$K(\vec\xi) = K(\vec m(\pi)) \subset \mathcal{H}_\gamma[\Theta] \subset \mathcal{H}_{\gamma(a,0)}(\kappa)$. Hence
$K(\vec\xi) \cup \{\pi, \gamma(a, 0)\} \subset \mathcal{H}_{\gamma(a,0)}(\kappa)$, and $\kappa \in OT$ by
$\gamma(a, 0) = \gamma \# a > 0$ and Definition 3.1.2h such that $\kappa < \pi$ and
$\mathcal{H}_\gamma(\kappa) \cap \pi \subset \kappa$. Moreover we have
$\forall i\,(K(\zeta_i(a)) \subset \mathcal{H}_{\max K(\zeta_i(a))}[\Theta])$ by
$\forall i\,(K(m_i(\pi)) \subset \mathcal{H}_{\max K(m_i(\pi))}[\Theta])$ and $\{\gamma, a\} \subset \mathcal{H}_\gamma[\Theta]$ with
$\Theta \subset \kappa$. In other words, $\kappa \in H(\vec\zeta(a), \pi, \gamma, \Theta)$.

By Lemma 5.1 we obtain $(\mathcal{H}_{\gamma(a,\kappa)+1}, \Theta \cup \{\kappa\}) \vdash^{\beta(a,\kappa)}_\kappa \Gamma^{(\kappa,\pi)}$, and
Lemma 4.7.2 with $\kappa \in \mathcal{H}_{\gamma(a,0)+1}[\Theta]$
$$(\mathcal{H}_{\gamma(a,\kappa)+1}, \Theta) \vdash^{\beta(a,\kappa)}_\kappa \Gamma^{(\kappa,\pi)} \tag{24}$$

If $\lambda = \pi$, then $\Gamma^{(\kappa,\pi)} \subset \Sigma_1(\kappa) \subset \Sigma_0(\lambda)$. We have
$\Theta \subset \psi_\pi(\hat a) = \beta$, and $\kappa \in \mathcal{H}_{\hat a}(\beta)$. Hence
$\{\gamma, \pi, a, \kappa\} \subset \mathcal{H}_{\hat a}(\beta)$, and
$\gamma(a, \kappa) = \gamma \# a \# \kappa < \gamma \# \omega^{\pi + a + 1} = \hat a$. Therefore
$\kappa < \beta(a, \kappa) \le \psi_\pi(\hat a) = \beta$. We obtain (22) by Persistency lemma 4.11.

Next consider the case $\lambda < \pi$. Then $\lambda < \kappa$ and $\Gamma^{(\kappa,\pi)} = \Gamma$. We have for (21),
$\forall d\,\forall \rho \in [\lambda, \kappa]\,(\Theta \subset \psi_\rho(\gamma(a, \kappa) + 1 \# d))$. By MIH on (24) we obtain
$(\mathcal{H}_{b_0+1}, \Theta) \vdash^{\beta_0}_{\beta_0} \Gamma$ for $\beta_0 = \psi_\lambda(b_0)$ with
$b_0 = (\gamma(a, \kappa) + 1) \# \omega^{\kappa + \beta(a,\kappa) + 1}$. We have
$b_0 = \gamma \# a \# \kappa \# 1 \# \omega^{\beta(a,\kappa)+1} < \gamma \# \omega^{\pi + a + 1} = \hat a$ by
$\beta(a, \kappa) < \pi$. This yields $\psi_\lambda(b_0) = \beta_0 < \beta = \psi_\lambda(\hat a)$ by $\Theta \subset \beta$ and
$\{\gamma, \kappa, \pi, a\} \subset \mathcal{H}_{\hat a}(\beta)$. Hence (22) follows.

In what follows suppose $k = 1$.

**Case 2.** The last inference rule is a $(rfl(\pi, 2, \vec\xi, \vec\nu))$.

We have an ordinal term $a_\ell \in \mathcal{H}_\gamma[\Theta] \cap a$, and a finite set $\Delta$ of
$\Sigma_2(\pi)$-sentences for which $(\mathcal{H}_\gamma, \Theta) \vdash^{a_\ell}_\pi \Gamma, \neg\delta$ holds for each
$\delta \in \Delta$. On the other hand we have sequences $\vec\nu, (\xi_2) * \vec 0 \in SD$ such that
$\vec\nu <_{sd} \xi_2$ and $K(\vec\nu) \cup K(\vec\xi) \subset \mathcal{H}_\gamma[\Theta]$ by (7), and an ordinal term
$a_r(\rho) \in \mathcal{H}_\gamma[\Theta \cup \{\rho\}] \cap a$ for which
$(\mathcal{H}_\gamma, \Theta \cup \{\rho\}) \vdash^{a_r(\rho)}_\pi \Gamma, \Delta^{(\rho,\pi)}$ holds for each
$\rho \in H(\vec\nu, \pi, \gamma, \Theta)$, where $\xi_2 \le_{sp} m_2(\pi)$.

Let $\rho := \psi^{\vec\nu}_\pi(\widehat{a_\ell} \# \pi)$ for $\widehat{a_\ell} = \gamma \# \omega^{\pi + a_\ell + 1}$. By the
assumption (21) we have $\Theta \subset \psi_\pi(\widehat{a_\ell}) \subset \rho$.
$K(\vec\nu) \cup \{\pi, \gamma, a\} \subset \mathcal{H}_\gamma[\Theta]$ yields
$K(\vec\nu) \cup \{\pi, \widehat{a_\ell}\} \subset \mathcal{H}_{\widehat{a_\ell} \# \pi}(\rho)$. Next consider the condition (4).
We have $\forall i\,(K(\nu_i) \subset \mathcal{H}_{\max K(\nu_i)}[\Theta])$ by (8), and hence
$\forall i\,(K(\nu_i) \subset \mathcal{H}_{\max K(\nu_i)}(\rho))$ by $\Theta \subset \rho$. Therefore $\rho \in OT$ by
Definition 3.1.2i. Moreover $\rho \in C(\pi, \gamma, \Theta)$, i.e.,
$\mathcal{H}_\gamma(\rho) \cap \pi \subset \rho \,\&\, \Theta \cap \pi \subset \rho$. Hence $\rho \in H(\vec\nu, \pi, \gamma, \Theta)$.

By Inversion lemma 4.9 we obtain for each $\delta \equiv (\exists x \in L_\pi\, \delta_1(x)) \in \Delta$ and each
$d \in Tm(\rho)$ with $|d| = \max(\{0\} \cup \mathsf{k}(d))$,
$(\mathcal{H}_{\gamma \# |d|}, \Theta \cup \mathsf{k}(d)) \vdash^{a_\ell}_\pi \Gamma, \neg\delta_1(d)$.

We have $\{\pi, \gamma, |d|\} \subset \mathcal{H}_{\gamma \# |d|}(\pi)$ by $|d| < \rho < \pi$, and this yields
$|d| \in \mathcal{H}_{\gamma \# |d|}(\psi_\pi(\gamma \# |d|)) \cap \pi \subset \psi_\pi(\gamma \# |d|)$. Hence
$|d| < \psi_\pi(\gamma \# |d|)$, and $\forall e\,(\Theta \cup \mathsf{k}(d) \subset \psi_\pi(\gamma \# |d| \# e))$, i.e.,
(21) holds for $\lambda = \pi$ and $\gamma \# |d|$. Let $\beta_d = \psi_\pi(\widehat{a_d})$ for
$\widehat{a_d} = \gamma \# |d| \# \omega^{\pi + a_\ell + 1} = \widehat{a_\ell} \# |d|$. SIH yields
$(\mathcal{H}_{\widehat{a_d}+1}, \Theta \cup \mathsf{k}(d)) \vdash^{\beta_d}_{\beta_d} \Gamma, \neg\delta_1(d)$, which in turn by
Boundedness lemma 4.10 yields
$(\mathcal{H}_{\widehat{a_\pi}+1}, \Theta \cup \mathsf{k}(d)) \vdash^{\beta_d}_{\beta_d} \Gamma, \neg\delta_1^{(\beta_d,\pi)}(d)$ for
$\widehat{a_\pi} = \gamma \# \pi \# \omega^{\pi + a_\ell + 1} = \widehat{a_\ell} \# \pi$. By persistency we obtain
$(\mathcal{H}_{\widehat{a_\pi}+1}, \Theta \cup \mathsf{k}(d)) \vdash^{\beta_d}_\rho \Gamma, \neg\delta_1^{(\rho,\pi)}(d)$ for
$\beta_d < \psi_\pi(\widehat{a_\pi}) = \rho \in \mathcal{H}_\gamma[\Theta]$. Since $d \in Tm(\rho)$ is arbitrary,
$(\bigwedge)$ yields
$$(\mathcal{H}_{\widehat{a_\pi}+1}, \Theta) \vdash^\rho_\rho \Gamma, \neg\delta^{(\rho,\pi)} \tag{25}$$

Now pick the $\rho$-th branch from the right upper sequents
$(\mathcal{H}_{\widehat{a_\pi}+1}, \Theta \cup \{\rho\}) \vdash^{a_r(\rho)}_\pi \Gamma, \Delta^{(\rho,\pi)}$.
By $\rho \in \mathcal{H}_{\widehat{a_\pi}+1}[\Theta]$ and Lemma 4.7.2 we obtain
$$(\mathcal{H}_{\widehat{a_\pi}+1}, \Theta) \vdash^{a_r(\rho)}_\pi \Gamma, \Delta^{(\rho,\pi)} \tag{26}$$

**Case 2.1.** $\lambda = \pi$. Then $\Delta^{(\rho,\pi)} \subset \Sigma_0(\lambda)$. Let $\beta_\rho = \psi_\pi(b_\rho)$ with
$b_\rho = \widehat{a_\pi} \# 1 \# \omega^{\pi + a_r(\rho) + 1} = \gamma \# \omega^{\pi + a_\ell + 1} \# \omega^{\pi + a_r(\rho) + 1} \# \pi \# 1$.
Then $\beta_\rho > \rho$ and $\forall d\,[\Theta \cup \{\rho\} \subset \psi_\pi(\widehat{a_\pi} + 1 \# d)]$. SIH yields for (26)
$$(\mathcal{H}_{b_\rho+1}, \Theta) \vdash^{\beta_\rho}_{\beta_\rho} \Gamma, \Delta^{(\rho,\pi)} \tag{27}$$
Several (cut)'s with (27), (25) yield $(\mathcal{H}_{\hat a+1}, \Theta) \vdash^{\beta_\rho + p}_{\beta_\rho} \Gamma$ for
$\beta_\rho \ge \rho$, $\widehat{a_\pi} < b_\rho < \hat a$ and some $p < \omega$, where
$\beta_\rho < \beta = \psi_\pi(\hat a)$ by $b_\rho < \hat a$. (22) follows.

**Case 2.2.** $\lambda < \pi$. Then $\lambda < \rho$ and $\Delta^{(\rho,\pi)} \subset \Sigma_1(\rho^+)$ with
$\rho^+ = \Omega_{\rho+1}$. SIH with (26) yields
$(\mathcal{H}_{b_\rho+1}, \Theta \cup \{\rho\}) \vdash^{\beta_{\rho^+}}_{\beta_{\rho^+}} \Gamma, \Delta^{(\rho,\pi)}$ for
$\beta_{\rho^+} = \psi_{\rho^+}(b_\rho) > \rho$, and by Lemma 4.7.2 we obtain
$$(\mathcal{H}_{b_\rho+1}, \Theta) \vdash^{\beta_{\rho^+}}_{\beta_{\rho^+}} \Gamma, \Delta^{(\rho,\pi)} \tag{28}$$
Several (cut)'s with (25), (28) yield $(\mathcal{H}_{b_0+1}, \Theta) \vdash^{\beta_{\rho^+}+p}_{\beta_{\rho^+}} \Gamma$ for
$\beta_{\rho^+} > \rho$ and
$b_0 = \gamma \# (\omega^{\pi + a_\ell + 1} \cdot 2) \# \omega^{\pi + a_r(\rho) + 1} \# 1 \ge \max\{b_\ell, b_\rho\}$.
Predicative cut-elimination lemma 4.12 yields for $\beta_1 = \varphi(\beta_{\rho^+})(\beta_{\rho^+} + p) < \rho^+$
$$(\mathcal{H}_{b_0+1}, \Theta) \vdash^{\beta_1}_\rho \Gamma \tag{29}$$
We obtain $\lambda < \rho \in \mathcal{H}_{b_0+1}[\Theta]$ by $\gamma < \widehat{a_\ell} < b_0$. MIH with (29) yields
$(\mathcal{H}_{c+1}, \Theta) \vdash^{\psi_\lambda c}_{\psi_\lambda c} \Gamma$ for $c = b_0 \# 1 \# \omega^{\rho + \beta_1 + 1}$. We obtain
$c = b_0 \# \omega^{\rho + \beta_1 + 1} \# 1 = \gamma \# (\omega^{\pi + a_\ell + 1} \cdot 2) \# \omega^{\pi + a_r(\rho) + 1} \# \omega^{\rho + \beta_1 + 1} \# 2
< \gamma \# \omega^{\pi + a + 1} = \hat a$ since $a_\ell, a_r(\rho) < a$ and $\rho, \beta_1 < \rho^+ < \pi$. Hence
$\psi_\lambda c < \psi_\lambda(\hat a) = \beta$, and (22) follows.

**Case 3.** The last inference introduces a $\Sigma_1(\lambda)$-sentence $(\forall x \in c\, \theta(x)) \in \Gamma$ for
$c \in Tm(\lambda)$. We have $(\mathcal{H}_\gamma, \Theta \cup \mathsf{k}(d)) \vdash^{a(d)}_\pi \Gamma, \theta(d)$ for each
$d \in Tm(|c|)$. Then we see from (23) that
$|d| < |c| \in \mathcal{H}_\gamma(\psi_\rho(\gamma \# e)) \cap \rho \subset \psi_\rho(\gamma \# e)$ for any $\rho \in [\lambda, \pi]$
and any $e$. Hence $|d| \in \psi_\rho(\gamma \# e)$. (21) is enjoyed for $\Theta \cup \mathsf{k}(d)$. SIH yields
$(\mathcal{H}_{\hat a+1}, \Theta \cup \mathsf{k}(d)) \vdash^{\beta_d}_{\beta_d} \Gamma, \theta(d)$ for $\beta_d = \psi_\lambda(\widehat{a(d)})$.
$(\bigwedge)$ yields (22) for $\beta = \psi_\lambda(\hat a) > \beta_d$.

**Case 4.** The last inference introduces a $\Sigma_1(\lambda)$-sentence $(\exists x \in L_\lambda\, \theta(x)) \in \Gamma$.
We have $(\mathcal{H}_\gamma, \Theta) \vdash^{a_0}_\pi \Gamma, \theta(d)$ for a $d \in Tm(\lambda)$. SIH yields
$(\mathcal{H}_{\hat a+1}, \Theta) \vdash^{\beta_0}_{\beta_0} \Gamma, \theta(d)$ for $\beta = \psi_\lambda(\hat a) > \psi_\lambda(\widehat{a_0}) = \beta_0$.
Without loss of generality we can assume $\mathsf{k}(d) \subset \mathsf{k}(\theta(d))$. Then we see from (23) that
$|d| \in \mathcal{H}_\gamma(\psi_\lambda(\gamma + 1)) \cap \lambda \subset \psi_\lambda(\gamma + 1) < \beta$. Thus (6) is enjoyed in
the following inference rule $(\bigvee)$. We obtain $(\mathcal{H}_{\hat a+1}, \Theta) \vdash^\beta_\beta \Gamma$ by a $(\bigvee)$.

**Case 5.** The last inference is a $(rfl(\tau, j, \vec\mu, \vec\nu))$ for a $\tau \in \mathcal{H}_\gamma[\Theta] \cap \pi$. We
have an $a_\ell < a$ and a finite set $\Delta$ of $\Sigma_j(\tau)$-sentences such that
$(\mathcal{H}_\gamma, \Theta) \vdash^{a_\ell}_\pi \Gamma, \neg\delta$ for each $\delta \in \Delta$. On the other hand we have a
sequence $\vec\nu$ and an ordinal term $a_r(\rho) < a$ for each $\rho \in H(\vec\nu, \tau, \gamma, \Theta)$ such that
$(\mathcal{H}_\gamma, \Theta \cup \{\rho\}) \vdash^{a_r(\rho)}_\pi \Gamma, \Delta^{(\rho,\tau)}$. By (23), for any
$\rho \in H(\vec\nu, \tau, \gamma, \Theta)$ we obtain
$$\forall e\,\forall \kappa\,[\max\{\tau + 1, \lambda\} \le \kappa \le \pi \Rightarrow \rho < \tau \in \mathcal{H}_\gamma(\psi_\kappa(\gamma \# e)) \cap \kappa \subset \psi_\kappa(\gamma \# e)] \tag{30}$$

**Case 5.1.** $\tau < \lambda$. Then $\rho < \psi_\kappa(\gamma \# e)$ for any $\kappa \in [\lambda, \pi]$ and $e$. From SIH
with (30) we obtain $(\mathcal{H}_{\hat a+1}, \Theta) \vdash^{\beta_\ell}_{\beta_\ell} \Gamma, \neg\delta$ for each $\delta \in \Delta$
with $\beta_\ell = \psi_\lambda(\widehat{a_\ell})$, and
$(\mathcal{H}_{\hat a+1}, \Theta \cup \{\rho\}) \vdash^{\beta_r(\rho)}_{\beta_r(\rho)} \Gamma, \Delta^{(\rho,\tau)}$ for each
$\rho \in H(\vec\nu, \tau, \gamma, \Theta)$ with $\beta_r(\rho) = \psi_\lambda(\widehat{a_r(\rho)})$. We see
$\max\{\beta_\ell, \beta_r(\rho), \tau\} < \beta = \psi_\lambda(\hat a)$, and an inference rule
$(rfl(\tau, j, \vec\mu, \vec\nu))$ yields $(\mathcal{H}_{\hat a+1}, \Theta) \vdash^\beta_\beta \Gamma$.

**Case 5.2.** $\lambda \le \tau$. Then $\Delta \cup \Delta^{(\rho,\tau)} \subset \Sigma_1(\tau^+)$, and
$\rho < \psi_\kappa(\gamma \# e)$ for $\tau < \kappa \le \pi$ and $e$ by (30). SIH yields
$(\mathcal{H}_{\widehat{a_\ell}+1}, \Theta) \vdash^{\beta_2}_{\beta_2} \Gamma, \neg\delta$ for each $\delta \in \Delta$, where
$\beta_2 = \psi_{\tau^+}(\widehat{a_\ell})$. On the other side SIH yields
$(\mathcal{H}_{\widehat{a_r(\rho)}+1}, \Theta \cup \{\rho\}) \vdash^{\beta_\rho}_{\beta_\rho} \Gamma, \Delta^{(\rho,\tau)}$ for each
$\rho \in H(\vec\nu, \tau, \gamma, \Theta)$, where $\beta_\rho = \psi_{\tau^+}(\widehat{a_r(\rho)})$. Predicative
cut-elimination lemma 4.12 yields $(\mathcal{H}_{\widehat{a_\ell}+1}, \Theta) \vdash^{\delta_2}_\tau \Gamma, \neg\delta$ and
$(\mathcal{H}_{\widehat{a_r(\rho)}+1}, \Theta \cup \{\rho\}) \vdash^{\delta_\rho}_\tau \Gamma, \Delta^{(\rho,\tau)}$ for
$\delta_2 = \varphi(\beta_2)(\beta_2)$ and $\delta_\rho = \varphi(\beta_\rho)(\beta_\rho)$. From these with the inference rule
$(rfl(\tau, j, \vec\mu, \vec\nu))$ we obtain
$$(\mathcal{H}_{\widehat{a_0}+1}, \Theta) \vdash^{\delta_0+1}_\tau \Gamma \tag{31}$$
where $\sup\{\delta_2, \delta_\rho : \rho \in H(\vec\nu, \tau, \widehat{a_0} + 1, \Theta)\} \le \delta_0 := \varphi(\beta_0)(\beta_0) \in
\mathcal{H}_{\widehat{a_0}+1}[\Theta]$ with $\sup\{\beta_2, \beta_\rho : \rho \in H(\vec\nu, \tau, \gamma, \Theta)\} \le \beta_0 := \psi_{\tau^+}(\widehat{a_0})$,
and $\sup\{a_\ell, a_r(\rho) : \rho \in H(\vec\nu, \tau, \gamma, \Theta)\} \le a_0 \in \mathcal{H}_\gamma[\Theta] \cap a$, cf. (10).

MIH with (31) yields $(\mathcal{H}_{\hat a+1}, \Theta) \vdash^\delta_\delta \Gamma$ for
$\delta = \psi_\lambda((\widehat{a_0} + 1) \# \omega^{\tau + \delta_0 + 2})$ and
$(\widehat{a_0} + 1) \# \omega^{\tau + \delta_0 + 2} < \hat a$. We have
$\delta = \psi_\lambda(\widehat{a_0} \# 1 \# \omega^{\tau + \delta_0 + 2}) < \psi_\lambda(\hat a) = \beta$ by $\widehat{a_0} < \hat a$ and
$\tau, \delta_0 < \tau^+ < \pi$ and $\tau \in \mathcal{H}_\gamma[\Theta]$. (22) follows.

**Case 6.** The last inference is a (cut). For an $a_0 < a$ and a $C$ with $rk(C) < \pi$, we have
$(\mathcal{H}_\gamma, \Theta) \vdash^{a_0}_\pi \Gamma, \neg C$ and $(\mathcal{H}_\gamma, \Theta) \vdash^{a_0}_\pi C, \Gamma$.

**Case 6.1.** $rk(C) < \lambda$. Then $C \in \Sigma_0(\lambda)$. SIH yields the lemma.

**Case 6.2.** $\lambda \le rk(C) < \pi$. Let $\rho^+ = (rk(C))^+ = \min\{\kappa \in Reg : rk(C) < \kappa\}$. Then
$C \in \Sigma_0(\rho^+)$ and $\lambda \le \rho \in \mathcal{H}_\gamma[\Theta] \cap \pi$. SIH yields
$(\mathcal{H}_{\widehat{a_0}+1}, \Theta) \vdash^{\beta_0}_{\beta_0} \Gamma, \neg C$ and
$(\mathcal{H}_{\widehat{a_0}+1}, \Theta) \vdash^{\beta_0}_{\beta_0} C, \Gamma$ for
$\beta_0 = \psi_{\rho^+}(\widehat{a_0}) \in \mathcal{H}_{\widehat{a_0}+1}[\Theta]$. By a (cut) we obtain
$(\mathcal{H}_{\widehat{a_0}+1}, \Theta) \vdash^{\beta_1}_{\beta_1} \Gamma$ for $\beta_1 = \max\{\beta_0, rk(C)\} + 1$ with
$\rho < \beta_1 < \rho^+$. Predicative cut-elimination lemma 4.12 yields
$(\mathcal{H}_{\widehat{a_0}+1}, \Theta) \vdash^{\delta_1}_\rho \Gamma$ for $\delta_1 = \varphi(\beta_1)(\beta_1)$, where
$\widehat{a_0} \in \mathcal{H}_{\widehat{a_0}+1}[\Theta]$, and $\forall e\,\forall \tau \in [\lambda, \rho]\,[\Theta \subset \psi_\tau(\widehat{a_0} \# e)]$ hold.
Hence MIH with $\rho \in \mathcal{H}_{\widehat{a_0}+1}[\Theta]$ yields $(\mathcal{H}_{b+1}, \Theta) \vdash^{\psi_\lambda(b)}_{\psi_\lambda(b)} \Gamma$
for $b = \widehat{a_0} \# 1 \# \omega^{\rho + \delta_1 + 1}$. We see $b < \hat a$ and $\psi_\lambda(b) < \psi_\lambda(\hat a) = \beta$, and
(22) follows.

**Case 7.** The last inference is an $(\Omega \in M_2)$. We have $(\mathcal{H}_\gamma, \Theta) \vdash^{a_\ell}_\pi \Gamma, C$ for an
$a_\ell < a$, and $(\mathcal{H}_\gamma, \Theta \cup \{\alpha\}) \vdash^{a_r(\alpha)}_\pi \neg C^{(\alpha,\Omega)}, \Gamma$ for an
$a_r(\alpha) < a$ for each $\alpha < \Omega$, where $C \in \Pi_2(\Omega)$.

The case $\lambda > \Omega$ is seen as in Case 5.1. The case $\lambda = \Omega$ is seen as in Case 5.2. ∎

## Proof of Theorem 1.1

Let $\Omega = \Omega_1$. Let $\mathsf{KP\Pi}_N \vdash \theta$. By Embedding lemma 4.14 pick an $m$ so that
$(\mathcal{H}_0, \emptyset) \vdash^{\mathbb{K} \cdot 2 + m}_{\mathbb{K} + m} \theta$. Predicative cut-elimination lemma 4.12 yields
$(\mathcal{H}_0, \emptyset) \vdash^{\omega_{m+1}(\mathbb{K}+1)}_{\mathbb{K}} \theta$ for
$\omega_m(\mathbb{K} \cdot 2 + m) < \omega_{m+1}(\mathbb{K} + 1)$. Lemma 5.2 yields
$(\mathcal{H}_{a+1}, \emptyset) \vdash^\beta_\beta \theta$ for $a = \omega^{\mathbb{K} + \omega_{m+1}(\mathbb{K}+1) + 1}$ and
$\beta = \psi_\Omega(a)$. Predicative cut-elimination lemma 4.12 yields
$(\mathcal{H}_{a+1}, \emptyset) \vdash^{\varphi(\beta)(\beta)}_0 \theta$. We obtain
$\varphi(\beta)(\beta) < \alpha := \psi_\Omega(\omega_n(\mathbb{K} + 1))$ for $n = m + 3$, and hence
$(\mathcal{H}_{\omega_n(\mathbb{K}+1)}, \emptyset) \vdash^\alpha_0 \theta$. Boundedness lemma 4.10 yields
$(\mathcal{H}_{\omega_n(\mathbb{K}+1)}, \emptyset) \vdash^\alpha_0 \theta^{(\alpha,\Omega)}$. Since each inference rule other than
reflection rules $(rfl(\pi, k, \vec\xi, \vec\nu))$ and $(\Omega \in M_2)$ is sound, we see by induction up to
$\alpha = \psi_\Omega(\omega_n(\mathbb{K} + 1))$ that $L_\alpha \models \theta$.

This completes a proof of Theorem 1.1. ∎
