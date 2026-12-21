# Noncyclic third lower central subgroup: Fourier positivity, multi-pair expanded slice, and enlarged-slice joint count

Unattributed primary-source excerpt of Section 23.2 (Theorem 23.2) from the internal companion note on finite nilpotent $p$-groups of class at most three with noncyclic third lower central subgroup $D = [G', G]$. Archived at `https://mathdiscoveries.org/results/wb-amit-g2-wall-a-multiletter` (`lean/sources/Noncyclic.md`) to provide a stable locator for the direct comparison in Section 10 of the companion preprint.

## Setup and Notation

Convention: $[a, b] = a^{-1} b^{-1} a b$, $[a, b, c] = [[a, b], c]$, additive notation on abelian groups when writing induced homomorphisms.

Throughout, $G$ is a finite nilpotent $p$-group of nilpotency class at most three, $A = G'$, $D = [A, G] \le Z(G)$, $W = A/D$, $V = G/A$, $W_1 = W / p W$, $V_1 = V / p V$, $\beta : V \times V \to W$, $\Gamma_1 : V_1 \to \operatorname{Hom}(W_1, D/D^p)$, $R_W = \bigcap_{v \in V_1} \ker \Gamma_1(v)$, $w_1 = \dim_{\mathbb{F}_p} W_1$, $w_{\mathrm{eff}} = \dim_{\mathbb{F}_p}(W_1 / R_W)$, and $K = \ker \Gamma_1$, $h = \operatorname{codim}(K)$. Concentrating exponent sums of $w \in F_k$ into $x^n$ and applying alternating Smith form on the last $k - 1$ letters gives

    w(x, u, v, z) = xⁿ ∏_(i=1)^q [x, u_i]^(b_i) [x, v_i]^(b'_i) ∏_(j=1)^ν [x, z_j]^(c_j) ∏_(i=1)^q [u_i, v_i]^(e_i) T(x, u, v, z),

with $v_p(e_1) \le v_p(e_2) \le \dots \le v_p(e_q)$ (and $b'_i = 0$ after $\mathrm{SL}_2(\mathbb{Z})$ pair orientation whenever needed).

## 23.2. Multi-pair expanded slice for arbitrary rank and arbitrary exponent of $D$

**Theorem 23.2 ($q_1$-pair expanded slice).**
Let $G$ be a finite class-$\le 3$ $p$-group ($p \ge 2$) with $D = [A, G]$ of
arbitrary exponent and rank $r := \dim_{\mathbb{F}_p}(D/D^p) \ge 1$ (arbitrary
$w_{\mathrm{eff}} \ge 1$). Suppose $w \in F_k$ ($k \ge 1$) has $p \mid n$ and
$q_1 \ge 1$ unit residual pairs ($p \nmid e_1, \dots, e_{q_1}$) after Smith
form and $\mathrm{SL}_2(\mathbb{Z})$ elimination of $[x, v_i]$ ($b'_i = 0$).
Put $\rho_{q_1} := \Pr_{u_1, \dots, u_{q_1} \in G}(\sum_{i=1}^{q_1} [A, u_i] = D)$.
Then for every $\beta$-isotropic subgroup $C \le V[n]$ ($\beta(C, C) = 0$ in $W$),

    N_(w, G)(1) ≥ |C| · ρ_(q_1) · |G|^(k−1),

and $\rho_{q_1} \ge 1 - \frac{p^r - 1}{p - 1} p^{-q_1}$. In particular:
1. *(All primes, arbitrary rank & exponent):* $N_{w, G}(1) \ge |G|^{k-1}$
   holds unconditionally whenever **$q_1 \ge r + 1$** (all $p \ge 2$) or
   **$q_1 \ge r$** (all odd $p \ge 3$), with zero hypotheses on $V, W, w_{\mathrm{eff}}$.
2. *(Binary rank-2 closure for $q_1 \ge 2$):* If $p = 2$, $r = 2$ (arbitrary
   exponent of $D$), and $w_{\mathrm{eff}} \ge 2$ on $D/D^2$, then
   $\rho_2 \ge 9/16 > 1/2$, so **$q_1 \ge 2$ unconditionally closes all arities
   $k \ge 1$ and all exponents** (leaving only $q_1 = 1, \exp(V) = 2, \rho < 1/2,
   \dim V \le w_1 + 1$ in the unit-pair lane for $D = C_2^2, w_{\mathrm{eff}} \ge 2$).

**Proof.** Set $H = \pi_V^{-1}(C) \le G$ ($|H| = |C| |A|$). As in Theorem N10,
$[H, H] \le D$ makes $H/D$ abelian and $x \mapsto x^n D$ a homomorphism
$H \to W$, so for fixed $(u_1, \dots, u_q, z_1, \dots, z_\nu)$ the mod-$D$ map
$(x, v_1, \dots, v_q) \mapsto x^n D + \sum b_i \beta(x, u_i) + \sum c_j \beta(x, z_j) + \sum e_i \beta(u_i, v_i)$
is a homomorphism $H \times G^q \to W$ whose kernel has density $\ge 1/|W|$.
Retain $(u_1, \dots, u_{q_1})$ with $\sum_{i=1}^{q_1} [A, u_i] = D$ (fraction
$\rho_{q_1}$). Shifting $(v_1, \dots, v_{q_1}) \mapsto (v_1 a_1, \dots, v_{q_1} a_{q_1})$
($a_i \in A$ independent uniform) preserves the mod-$D$ kernel, all
$x$-commutators (as $b'_i = 0$), and all triples, while multiplying $w$ by
$\prod_{i=1}^{q_1} [u_i, a_i]^{e_i}$. Since $p \nmid e_i$ ($1 \le i \le q_1$),
this homomorphism $A^{q_1} \to D$ has image $\sum_{i=1}^{q_1} [A, u_i] = D$,
hence is uniform on $D$ (hitting $w^{-1}$ with probability $1/|D|$). Thus
$\Pr(w = 1) \ge (|C| |A| / |G|) \rho_{q_1} / (|W| |D|) = |C| \rho_{q_1} / |G|$.

By Burnside's basis theorem on $D$, $\sum_{i=1}^{q_1} [A, u_i] \neq D$ iff some
projective $[\chi] \in \mathbb{P}((D/D^p)^*)$ satisfies $u_1, \dots, u_{q_1} \in K_\chi := \ker(\chi \circ \Gamma_1)$.
Since $[A, G] = D$, each $K_\chi$ is a proper subspace of $V_1$ ($\operatorname{codim} K_\chi = d(\chi) \ge 1$),
so the union bound over all $(p^r - 1)/(p - 1)$ projective points gives
$\rho_{q_1} \ge 1 - \frac{p^r - 1}{p - 1} p^{-q_1}$. Taking any cyclic
$C \cong C_p \le V[p] \le V[n]$ ($\beta(C, C) = 0$) yields $p \rho_{q_1} \ge 1$
under (1) (`burnside_q1_threshold` in `NoncyclicJoint.lean`). For (2),
order the three kernels $K_i$ by codimension $d_1 \le d_2 \le d_3$.
Any two distinct nonzero characters of $D/D^2$ span its dual, so
$K_i \cap K_j = K$ for $i \ne j$ and $1 \le d_1 \le d_2 \le d_3 \le h \le d_1+d_2$.
Inclusion-exclusion on the three events that all $j$ endpoints belong
to a given $K_i$ gives, for $j=1,2$,

$$\rho_j = 1 - \sum_{i=1}^3 2^{-j d_i} + 2 \cdot 2^{-j h}.$$

We handle $d_3=1$ by hand. All three codimensions then equal one.
If $h=2$, the formula gives $\rho_1=1-3/2+2/4=0$, contradicting
Lemma N11a applied to $G/D^2$, whose third layer is $D/D^2$ and
whose induced action is precisely $\Gamma_1$ with $w_{\mathrm{eff}}\ge 2$.
If $h=1$, all three kernels equal $K$, so $\rho_2=1-1/4=3/4$.
For $d_3\ge 2$, and only in this range, `rho2_binary_weff2` in
`NoncyclicJoint.lean` gives $\rho_2\ge 9/16$ from the displayed formula.
Thus $|C|\rho_2\ge 9/8>1$ in both possible cases. $\square$

## Verification Scope Note for §23.2

- **Exact rational checks:** Among tuples with $1 \le d_1 \le d_2 \le d_3 \le 7$ and $d_3 \le h \le d_1 + d_2$, excluding $(1, 1, 1, 2)$ (where $\rho_1 = 0$), the remaining $191$ tuples have minimum $\rho_2 = 9/16$, including $(1, 1, 1, 1)$ with $\rho_2 = 3/4$. All $114$ tested Burnside $(p, r, q_1)$ cases satisfy $p \rho_{q_1} \ge 1$.
- **Lean 4 scope in the companion note (`NoncyclicJoint.lean`):** Formalizes the arithmetic threshold lemmas `burnside_q1_threshold` and `rho2_binary_weff2`; the group reductions, character averages, and probability bounds in §23.2 are written arguments rather than end-to-end formalized theorems.
