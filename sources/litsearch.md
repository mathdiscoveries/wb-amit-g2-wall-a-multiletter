# Prior work

**Question searched.** Lower bounds $N_{w,G}(1) \ge |G|^{k-1}$ for word maps on finite $p$-groups of nilpotency class three with noncyclic $\gamma_3(G)$, and sharp lower bounds for the probability that random members of a linear family of matrices over $\mathbb{F}_p$ have jointly spanning images.

**Outcome.** No earlier proof of Theorem 2 or Theorem 3 of `target.md`, nor of the bounds in Theorems W1 and W3, in this generality was found in the searches logged below. These related results need care. The internal note in `Noncyclic.md` already proves part of Theorem 3. A separate preprint (doi:10.5281/zenodo.25554207) and Proposition 1.3 of Levy (2011) prove the bound for every word on some class-three groups; Zweiman (2026) and Ferudun (2026) state such results too. Wang and Zheng (2026) show that the corresponding bound for nonidentity fibres is false.

## Searches

| Date | Source | Queries |
|---|---|---|
| 2026-12-18 | Google Scholar | `"Amit conjecture" "nilpotent" "class 3" OR "class three"`; `"word map" "nilpotent" "probability" "commutator" "Amit"`; `"subspace of matrices" "rank" "finite field" "span" probability`; `"Amit" "Vishne" "word" "nilpotent" "p-group"` |
| 2026-12-18 | CORE | `title:(Amit AND conjecture) OR abstract:(Amit AND conjecture AND nilpotent)` (31 results); `title:(word AND maps AND nilpotent)` (none) |
| 2026-12-18 | arXiv | `all:"Amit conjecture" OR (all:"word maps" AND all:"nilpotent" AND all:"probability")` (5 results); `all:"word map" AND all:"p-group" AND all:"class 3"` (none) |
| 2026-12-18 | arXiv, submissions from 2026-06-01 to 2026-12-18 | three keyword queries, with 0, 6 and 96 results; all 96 were read and are unrelated. A broader query on `nilpotent` matched 758 submissions, returned only 200 and was not used |
| 2026-12-18 | Hexagon | `Amit conjecture nilpotent word map` (none) |
| 2026-12-18 | OEIS | `2,8,20,40,70` (1 result) |
| 2026-12-18 | zbMATH | `"Amit conjecture" nilpotent` (1 result) |
| 2026-12-18 | Public preprint repositories | 19 matches read, all unrelated |
| 2026-12-21 | Hexagon | Wang and Zheng (2026) found and read; the keyword query of 2026-12-18 had missed it |

## Closest results

- **Internal note, Theorem 23.2** (unattributed, 2026; excerpt in `Noncyclic.md`). For $p \mid n$ it proves $N_{w,G}(1) \ge |G|^{k-1}$ when $q_1 \ge r + 1$ (all $p$) or $q_1 \ge r$ (odd $p$), and when $p = 2$, $r = 2$, $w_{\mathrm{eff}} \ge 2$ and $q_1 \ge 2$. Beyond it, `target.md` has $q_1 = r - 1$ for $r \ge 3$ and every prime, and $q_1 = r$ at $p = 2$ with no condition on $w_{\mathrm{eff}}$.
- **M. Levy (2011)**, *On the probability of satisfying a word in nilpotent groups of class 2*, arXiv:1101.4286. Attributes the conjecture for finite nilpotent groups to Alon Amit, and proves the bound for all words in class two. Proposition 1.3 passes the bound from $H$ to $B \rtimes H$ for abelian $B$; this covers the class-three groups $B \rtimes H$ with $H$ of class at most two, such as $U_4(\mathbb{F}_q)$.
- **A. Iñiguez Goizueta and J. Sangroniz (2014)**, *Words and characters in finite p-groups*, arXiv:1406.5395. An independent proof in class two for all primes (Theorem 2.4), and a stronger bound in odd order by characters (Theorem 4.3). Class three is not treated.
- **R. D. Camina, A. Iñiguez and A. Thillaisundaram (2020)**, *Word problems for finite nilpotent groups*, arXiv:2005.03634. States the conjecture, as Amit's, and its generalized form, with results in class two.
- **R. D. Camina, W. Cocke and A. Thillaisundaram (2022)**, *The Amit-Ashurst conjecture for finite metacyclic p-groups*, arXiv:2201.04860. Covers finite $p$-groups with a cyclic maximal subgroup.
- **H. Kishnani and A. Kulshrestha (2023)**, *Automorphic word maps and Amit–Ashurst conjecture*, arXiv:2309.09010. Class two.
- **M. Levy (2016)**, *Enumerating fibres of commutator words over p-groups*, arXiv:1602.04093. Commutator words. General words in class three are not treated.
- **I. de las Heras, T. Toti and M. Vannacci (2026)**, *Engel probability in wreath products of p-groups*, arXiv:2607.11605. Corollary C proves the bound for Engel words $e_n$ with $n=p^m$ on the wreath products $C_p \wr C_{p^k}$.
- **Words known on every finite group.** If the counting function of $w$ is a character, the identity bound follows. A. Iñiguez Goizueta and J. Sangroniz, arXiv:1406.5395, Section 3, list such words: $[x,y]$, words in which every letter occurs exactly twice with exponents $1$ and $-1$, and products in disjoint letters. The bound also holds for $[w',y]$ with $y$ not in $w'$, because every irreducible character has a nonnegative coefficient in the counting function; the function itself is not a character for every $w'$, although Section 3 lists it as one. See also A. Amit and U. Vishne (2011), *Characters and solutions to equations in finite groups*, DOI:10.1142/S0219498811004690, Theorem 4.11, for left-normed commutators in distinct letters.
- **W. Cocke and M.-C. Ho (2018)**, *The Probability Distribution of Word Maps on Finite Groups*, arXiv:1807.07111. Relates the distribution of word maps to nilpotency.
- **S. Wang and Z. Zheng (2026)**, *Explicit finite p-group counterexamples to the Amit–Ashurst conjecture*, https://hexagonmath.org/2610.00563v1. A class-two group and a word with a nonidentity fibre smaller than $|G|^{k-1}$. The identity fibre is unaffected (Remark 5.4), and so are Theorems 2 and 3.
- **T. B. Hughes (2026)**, *Identity fibres of word maps on finite nilpotent groups of class at most three whose Sylow third layers are cyclic or elementary abelian of rank two*, doi:10.5281/zenodo.25554207. Theorem 1 proves the bound for every word when $\gamma_3$ of each Sylow subgroup is cyclic or $C_p \times C_p$. For these groups it contains Theorem 3.
- **H. Zweiman (2026)**, *Word fibres over finite chain rings and the Amit–Ashurst conjecture for metacyclic groups*, unrefereed draft, https://github.com/Hwzw/algebra-number-theory-drafts/blob/b84060823a0765d09085c810b809d4e8fbfab21e/papers/P38-chain-ring-word-fibres/manuscript.md. Theorems 1.1 to 1.3 state the bound at every attained value for finite nilpotent metacyclic groups, for finite $p$-groups with an elementary abelian normal subgroup and cyclic quotient, and for certain extensions of modules over finite chain rings by cyclic $p$-groups. Proofs not checked.
- **A. Ferudun (2026)**, *Exact Word-Map Distributions on Four-by-Four Unitriangular Groups*, doi:10.5281/zenodo.23142917. Corollary 3 states the bound at every attained value for $U_4(\mathbb{F}_q)$, and Proposition 4 the identity bound for all full unitriangular groups. Proofs not checked.
- The last three works were added on 2026-12-25. They did not come from the searches above.

## Spanning probabilities

- **G. N. Alfarano and E. Byrne (2025)**, arXiv:2305.07567, and **K. Imamura (2026)**, arXiv:2612.06942. Related counts of tuples of rank-metric codewords with full joint support. They are background for $\rho_t$.
- arXiv:1908.04169, on tensors of high analytic rank, was returned by the search and is not relevant.
- OEIS A007290 is classical background and is not used.

## Not searched

- Books in print.
- Full texts behind paywalls were not read. One such work came up in the searches: S. K. Prajapati and R. K. Nath (2018), *On the number of solutions of a generalized commutator equation in finite groups*, DOI:10.1007/s10474-018-0863-2 (not opened; a 2016 preprint by the same authors, *On Generalized Commutator*, arXiv:1605.01264, was read). Nothing here relies on it, and for this reason it is not cited as a reference.
- OpenAlex and Semantic Scholar, which were refusing requests at the time.
- Stack Exchange comments, ResearchGate, the Zenodo API, HAL, erdosproblems.com and OSF.
