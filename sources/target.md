# Lower Bounds on Identity-Fibre Sizes of Word Maps in Finite Class-$\le 3$ $p$-Groups

Two main theorems bound from below the number of solutions of $w = 1$ in a finite $p$-group of nilpotency class at most three, for words with enough unit commutator pairs. Fourteen supporting results lead to them, among them a sharp bound on the probability that random members of a linear family have jointly spanning images. The proofs are in `proof.md`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Definitions and Notation

Fix a prime $p \ge 2$. Throughout, commutators are $[a, b] := a^{-1} b^{-1} a b$ and $[a, b, c] := [[a, b], c]$.

- **$F_k$:** The free group on $k \ge 1$ letters, with lower central series $\gamma_1(F_k) := F_k$ and $\gamma_{i+1}(F_k) := [\gamma_i(F_k), F_k]$.
- **$N_{w, G}(1)$:** For a word $w \in F_k$ and a finite group $G$, the number of $k$-tuples $(g_1, \dots, g_k) \in G^k$ satisfying $w(g_1, \dots, g_k) = 1$; equivalently $N_{w, G}(1) = |G|^k \Pr_{G^k}(w = 1)$ under the uniform distribution on $G^k$.
- **Nilpotency class:** A group $G$ has nilpotency class at most $3$ if $\gamma_4(G) = \{1\}$, where $\gamma_1(G) := G$ and $\gamma_{i+1}(G) := [\gamma_i(G), G]$.
- **$A$ and $D$:** For a finite $p$-group $G$ of nilpotency class at most $3$, $A := G' = \gamma_2(G)$ (abelian by Lemma N0.4) and $D := [A, G] = \gamma_3(G) \le Z(G)$, with arbitrary exponents of $G$, $A$, and $D$.
- **$W$ and $V$:** The abelian quotients $W := A / D$ (central in $G / D$) and $V := G / A$.
- **$\beta$ (and $\beta_1$):** The alternating biadditive map $\beta : V \times V \to W$ induced by $(g, h) \mapsto [g, h] D$, and its alternating $\mathbb{F}_p$-bilinear reduction $\beta_1 : V_1 \times V_1 \to W_1$ induced by $(g, h) \mapsto [g, h] \bmod (D A^p)$.
- **$V_1$, $W_1$, $D_1$:** The elementary abelian $\mathbb{F}_p$-vector spaces $V_1 := V / p V$, $W_1 := W / p W$, and $D_1 := D / D^p$.
- **$r$:** The $\mathbb{F}_p$-rank $r := \dim_{\mathbb{F}_p}(D / D^p) = \dim_{\mathbb{F}_p} D_1$ of $D$.
- **$d$:** The $p$-rank $d := \dim_{\mathbb{F}_p}(V / p V) = \dim_{\mathbb{F}_p}(V[p])$ of $V$, where $V[p] := \{v \in V : p v = 0\}$.
- **$s_2$:** When $p = 2$, $s_2 := \dim_{\mathbb{F}_2}\bigl((2 V)[2]\bigr)$, where $(2 V)[2] = 2 V \cap V[2]$.
- **$\Gamma_1$:** The $\mathbb{F}_p$-linear map $\Gamma_1 : V_1 \to \operatorname{Hom}_{\mathbb{F}_p}(W_1, D_1)$ induced by $(v, w) \mapsto [a, g] \bmod D^p$ for lifts $a \in A$ of $w \in W_1$ and $g \in G$ of $v \in V_1$.
- **Spanning image:** A linear map $\Gamma : V_1 \to \operatorname{Hom}_{\mathbb{F}_p}(W_1, D_1)$ between finite-dimensional $\mathbb{F}_p$-vector spaces has *spanning image* if $\sum_{v \in V_1} \operatorname{im}\Gamma(v) = D_1$. (For $\Gamma_1$, this holds automatically because $D = [A, G]$.)
- **$R_W$:** For a linear map $\Gamma : V_1 \to \operatorname{Hom}_{\mathbb{F}_p}(W_1, D_1)$, the common kernel $R_W := R_W(\Gamma) := \bigcap_{v \in V_1} \ker \Gamma(v) \le W_1$.
- **$w_{\mathrm{eff}}$ (and $w_1$, $m(\Gamma)$, $h$, $t_{\min}(\Gamma)$):** The effective dimension $w_{\mathrm{eff}} := w_{\mathrm{eff}}(\Gamma) := \dim_{\mathbb{F}_p}(W_1 / R_W)$ (with $w_1 := \dim_{\mathbb{F}_p} W_1$). Also $m(\Gamma) := \max_{v \in V_1} \operatorname{rank} \Gamma(v)$, $h := \operatorname{codim}_{V_1}(\ker \Gamma)$, and $t_{\min}(\Gamma) := \min\{t \ge 1 : \rho_t(\Gamma) > 0\}$, which is used only for $\Gamma$ with spanning image, where the minimum exists.
- **$\rho_t$:** For a linear map $\Gamma : V_1 \to \operatorname{Hom}_{\mathbb{F}_p}(W_1, D_1)$ and an integer $t \ge 0$,
  $$\rho_t(\Gamma) := \Pr_{u_1, \dots, u_t \in V_1}\!\left(\sum_{i=1}^t \operatorname{im}\Gamma(u_i) = D_1\right),$$
  where $u_1, \dots, u_t$ are independent and uniform in $V_1$. For $\Gamma = \Gamma_1$ in a finite class-$\le 3$ $p$-group $G$, Burnside's basis theorem on $D$ gives $\rho_t(\Gamma_1) = \Pr_{u_1, \dots, u_t \in G}\!\left(\sum_{i=1}^t [A, u_i] = D\right)$.
- **$P_p(a, m)$:** For integers $a \ge 0$ and $m \ge 0$,
  $$P_p(a, m) := \begin{cases} 1 & \text{if } a = 0, \\ 0 & \text{if } a > m, \\ \displaystyle\prod_{j=0}^{a - 1} \bigl(1 - p^{-(m - j)}\bigr) & \text{if } 1 \le a \le m. \end{cases}$$
- **$Q_p(r, t)$:** For integers $r \ge 2$ and $t \ge 0$,
  $$Q_p(r, t) := (1 - p^{-t}) P_p(r - 1, t) = \begin{cases} 0 & \text{if } 0 \le t < r - 1, \\ (1 - p^{-t})\displaystyle\prod_{j=0}^{r - 2} \bigl(1 - p^{-(t - j)}\bigr) & \text{if } t \ge r - 1. \end{cases}$$
  (Inside the induction of Theorem W3, the convention $Q_p(1, m) := P_p(1, m) = 1 - p^{-m}$ is also used.)
- **Normalization and $q_1$:** As in Definition N0.3, a *normalization* of $w \in F_k$ is a choice of $(\phi, (x, u_1, v_1, \dots, u_q, v_q, z_1, \dots, z_\nu), n, b, c, e, T)$ with $\phi \in \operatorname{Aut}(F_k)$, $1 + 2q + \nu = k$, $e_i \neq 0$, $T$ a product of integer powers of triple commutators of letters, and
  $$\phi(w) \equiv x^n \prod_{i=1}^q [x, u_i]^{b_i} \prod_{j=1}^\nu [x, z_j]^{c_j} \prod_{i=1}^q [u_i, v_i]^{e_i} \, T \pmod{\gamma_4(F_k)}.$$
  For a prime $p$, its number of *unit residual pairs* is $q_1 := |\{i \in \{1, \dots, q\} : p \nmid e_i\}|$.
- **Commutator matrix:** For $h \in F_k$ and letters $g_r \ne g_s$, let $\theta_{r,s} : F_k \to H_3(\mathbb{Z})$ be the homomorphism to the discrete Heisenberg group sending $g_r \mapsto (1, 0, 0)$, $g_s \mapsto (0, 1, 0)$ and every other letter to the identity. Here $H_3(\mathbb{Z})$ is $\mathbb{Z}^3$ with $(x_1, y_1, z_1)(x_2, y_2, z_2) = (x_1 + x_2, y_1 + y_2, z_1 + z_2 + x_1 y_2)$. The matrix $M(h) \in M_k(\mathbb{Z})$ has as $(r, s)$ entry the third coordinate of $\theta_{r,s}(h)$, and $0$ on the diagonal. On $\gamma_2(F_k)$ it is the alternating matrix of commutator exponents of $h$ modulo $\gamma_3(F_k)$.

---

## Main Theorems

**Theorem 2 (Corollary W3.1).** Let $p \ge 2$ be any prime, and let $G$ be any finite $p$-group of nilpotency class at most $3$ (with arbitrary exponents of $G$, $A$, and $D$) such that $r := \dim_{\mathbb{F}_p}(D / D^p) \ge 3$. For every integer $k \ge 1$ and every word $w \in F_k$ that admits a normalization with at least $r - 1$ unit residual pairs ($q_1 \ge r - 1$),
$$N_{w, G}(1) \ge |G|^{k - 1}.$$

**Theorem 3 (Corollary W2.1).** Let $p \ge 2$ be any prime, and let $G$ be any finite $p$-group of nilpotency class at most $3$ (with arbitrary exponents of $G$, $A$, and $D$) such that $r := \dim_{\mathbb{F}_p}(D / D^p) \ge 1$. For every integer $k \ge 1$ and every word $w \in F_k$ that admits a normalization with at least $r$ unit residual pairs ($q_1 \ge r$),
$$N_{w, G}(1) \ge |G|^{k - 1}.$$

The theorems keep the numbers they have in the companion paper; the labels in parentheses are those used in `proof.md`.

For rank $r \ge 3$, Theorems 2 and 3 do not cover words all of whose normalizations have fewer than $r - 1$ unit residual pairs, including words with no unit pairs at all. For these words the inequality $N_{w, G}(1) \ge |G|^{k - 1}$ remains open in general. The case $p \nmid n$ is an easy exception: restricting $x$ to $A$ makes $x \mapsto \phi(w)(x, u, v, z)$ a bijection on $A$ for every fixed $(u, v, z) \in G^{k - 1}$, which gives the inequality whatever $q_1$ is.

---

## Supporting Results

**Lemma N0.1(1) (companion Lemma 6).** For every $\phi \in \operatorname{Aut}(F_k)$, every $w \in F_k$ and every finite group $G$, $N_{\phi(w), G}(1) = N_{w, G}(1)$.

**Lemma N0.1(2) (companion Lemma 7).** Let $G$ be a finite group of nilpotency class at most $3$. If $w, w' \in F_k$ satisfy $w w'^{-1} \in \gamma_4(F_k)$, then $N_{w, G}(1) = N_{w', G}(1)$.

**Lemma N0.2 (companion Lemma 8).** For $k \ge 1$, every $w \in F_k$ has a normalization with $n \ge 0$, all $e_i > 0$, and $e_i \mid e_j$ whenever $i \le j$. By the definition of a normalization, it has no $[x, v_i]$ factors.

**Lemma N0.3, invariance for a fixed first step (companion Lemma 9).** Fix a word $w_1 \in \gamma_2(F_{m+1})$, and let $B \in M_m(\mathbb{Z})$ be its commutator matrix $M(w_1)$ restricted to the last $m$ letters. Let $2q \le m$ and let $P \in \mathrm{GL}_m(\mathbb{Z})$ be such that $P B P^T$ is the block-diagonal matrix with blocks $\begin{pmatrix} 0 & e_i \\ -e_i & 0 \end{pmatrix}$, $1 \le i \le q$, followed by zeros. Then for every prime $p$,
$$2 \cdot |\{i : p \nmid e_i\}| = \operatorname{rank}_{\mathbb{F}_p}(B \bmod p).$$
So the count does not depend on $P$. The word $w_1$ is fixed here, not merely the letter $x$; nothing is claimed about different choices of the first step.

**Lemma N0.4 (companion Lemma 11).** Let $G$ be a group of nilpotency class at most $3$, $A = \gamma_2(G)$ and $D = \gamma_3(G)$.
1. $D$ is central in $G$.
2. $A$ is abelian.
3. $[g_1 a_1, g_2 a_2, g_3 a_3] = [g_1, g_2, g_3]$ for all $g_i \in G$ and $a_i \in A$.
4. For $u, v \in G$, $a \in A$ and $e \in \mathbb{Z}$: $[u, v a] = [u, v][u, a]$, the element $[u, a]$ is central, and $[u, v a]^e = [u, v]^e [u, a]^e$.
5. For fixed $g \in G$, $[a b, g] = [a, g][b, g]$ for $a, b \in A$, and $[d, g] = 1$ for $d \in D$.

In the next results, $V_1, W_1, D_1$ are finite-dimensional $\mathbb{F}_p$-vector spaces and $\Gamma : V_1 \to \operatorname{Hom}_{\mathbb{F}_p}(W_1, D_1)$ is linear with spanning image; $r := \dim D_1$. In statements about a group $G$, $\Gamma = \Gamma_1$.

**Lemma W0.1 (companion Lemma 12).** Let $r \ge 1$.
1. $t_{\min}(\Gamma)$ is attained: $t_{\min}(\Gamma) \ge 1$ and $\rho_{t_{\min}}(\Gamma) > 0$. Moreover $r \le t_{\min}(\Gamma) \, m(\Gamma)$ and $t_{\min}(\Gamma) \le r - m(\Gamma) + 1$.
2. If $r \ge 2$ and $w_{\mathrm{eff}}(\Gamma) \ge 2$, then $m(\Gamma) \ge 2$ and $t_{\min}(\Gamma) \le r - 1$.

**Theorem W0.2 (companion Theorem 13).** Let $G$ be a finite $p$-group of class at most $3$ with $r \ge 1$. Then $r \le 2 w_{\mathrm{eff}} \, m(\Gamma_1)$, $m(\Gamma_1) \le w_{\mathrm{eff}}$, $t_{\min}(\Gamma_1) \le r - m(\Gamma_1) + 1$ and $t_{\min}(\Gamma_1) \le 2 w_{\mathrm{eff}}$. In particular $r \le 2 w_{\mathrm{eff}}^2$.

**Corollary W0.3 (companion Corollary 14).** Let $G$ be a finite $p$-group of class at most $3$ with $r \ge 3$. Then $w_{\mathrm{eff}} \ge 2$, $m(\Gamma_1) \ge 2$, $d \ge 3$ and $t_{\min}(\Gamma_1) \le r - 1$.

**Theorem W1 (companion Theorem 15).** For every $t \ge 0$,
$$P_p(r, t) \le P_p(\min(r, h), t) \le \rho_t(\Gamma).$$
If $w_{\mathrm{eff}}(\Gamma) = 1$, then $h = r$ and $\rho_t(\Gamma) = P_p(r, t)$.

**Corollary W1.1 (companion Corollary 16).** Let $1 \le r \le t$.
1. If $p = 2$, then $\frac14 < \frac{147}{512} < P_2(r, r) \le \rho_t(\Gamma)$.
2. If $p \ge 3$, then $\frac1p < \frac12 \le 1 - \frac{1}{p - 1} < \frac{p^2 - p - 1}{p^2} < P_p(r, r) \le \rho_t(\Gamma)$, and $\frac{p^2 - p - 1}{p^2} \ge \frac59$.

**Theorem W2 (companion Theorem 19).** Let $G$ be a finite $p$-group of class at most $3$ with $r \ge 1$, let $k \ge 1$ and $w \in F_k$, and take any normalization of $w$ with $p \mid n$ and $q_1 \ge 1$. Let $\rho_{q_1} = \Pr_{u_1, \dots, u_{q_1} \in G}(\sum_i [A, u_i] = D)$.
1. If $p$ is odd, or $p = 2$ and $4 \mid n$, then $|G| \Pr_{G^k}(w = 1) \ge p^d \rho_{q_1}$.
2. If $p = 2$ and $n \equiv 2 \pmod 4$, then $|G| \Pr_{G^k}(w = 1) \ge 2^{\lceil (d + s_2)/2 \rceil} \rho_{q_1}$.

If $\rho_{q_1} = 0$, both bounds are trivial.

**Lemma W3.0 (companion Lemma 17).** Let $q(v) = \sum_{i, j} a_{ij} v_i v_j$ be a homogeneous polynomial of degree $2$ over $\mathbb{F}_p$ in $n$ variables that is not identically zero as a function on $\mathbb{F}_p^n$. Then $\Pr_{v \in \mathbb{F}_p^n}(q(v) \ne 0) \ge (1 - p^{-1})^2$.

**Theorem W3, lower bound (companion Theorem 4).** Let $r \ge 2$ and $w_{\mathrm{eff}}(\Gamma) \ge 2$. Then $\rho_t(\Gamma) \ge Q_p(r, t)$ for every $t \ge 1$.

**Theorem W3, sharpness (companion Theorem 5).** For every prime $p$, every $r \ge 2$ and every $t \ge 1$ there is a linear map $\Gamma : \mathbb{F}_p^r \to \operatorname{Hom}_{\mathbb{F}_p}(\mathbb{F}_p^2, \mathbb{F}_p^r)$ with spanning image, $w_{\mathrm{eff}}(\Gamma) = 2$ and $\rho_t(\Gamma) = Q_p(r, t)$.

---

## Textbook Facts Used

1. **Finite abelian $p$-groups and $p$-groups:** $|V[p]| = |V / p V|$; Burnside's basis theorem on a finite abelian $p$-group $D$ (a subgroup $H \le D$ equals $D$ iff $H D^p = D$); the power map $a \mapsto a^n$ is an automorphism of a finite abelian $p$-group whenever $p \nmid n$; and a finite $p$-group whose abelianization is cyclic is abelian.
2. **Commutator identities in class $\le 2$ and $\le 3$:** Hall collection in a group of nilpotency class at most $2$, namely $(x y)^n = x^n y^n [y, x]^{\binom{n}{2}}$ for all $n \in \mathbb{Z}$ (used in Theorem W2), and the collapse of the Hall–Witt identity (proved in Lemma N0.2) to the Jacobi identity $[[x, y], z][[y, z], x][[z, x], y] = 1$ in class at most $3$ (used in Theorem W0.2).
3. **Linear algebra over $\mathbb{F}_p$:** The row-by-row count of full-rank $h \times t$ matrices over $\mathbb{F}_p$ giving $P_p(h, t)$ (used in Theorems W1 and W3); orthogonal splitting of a hyperbolic plane for a nondegenerate isotropic symmetric bilinear form over $\mathbb{F}_p$ with $p$ odd (used in Lemma W3.0); and rank invariance under congruence $\bar{P} \bar{A} \bar{P}^T$ for invertible $\bar{P}$ (used in Definition N0.3).
4. **Multilinear leading-monomial bound over $\mathbb{F}_2$:** A nonzero multilinear polynomial of degree at most $m_0$ on $\mathbb{F}_2^N$ is nonzero on at least $\max(1, 2^{N - m_0})$ points (sketched in-line in Theorem W2 and Lemma W3.0).
5. **Elementary number theory and inequalities:** Euclidean division in $\mathbb{Z}$ (used in Lemma N0.2) and Weierstrass's product inequality $\prod_{j=k}^r (1 - x_j) \ge 1 - \sum_{j=k}^r x_j$ for $x_j \in [0, 1]$ (proved in-line in Corollary W1.1).

---

## What Is Not Claimed

- That the inequality $N_{w, G}(1) \ge |G|^{k - 1}$ holds for all words on finite class-$\le 3$ $p$-groups of rank $r \ge 3$.
- That the threshold $r - 1$ on the number of unit residual pairs is sharp for words. The sharpness in Theorem W3 concerns abstract linear families over $\mathbb{F}_p$ only.
- Anything about fibres over elements other than the identity.
- That $q_1$ is the same for all normalizations of a word.
