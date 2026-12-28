"""Hermetic exact diagnostics for wb-amit-g2-wall-a-multiletter.

The probability products P_p and Q_p give the constants in the spanning
and fibre bounds by exact rational arithmetic. Separate checks enumerate
small sharpness examples and compute the group examples.
"""

# Standard Library
import itertools
import json
import math
import pathlib
import re
import sys
from fractions import Fraction

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

# First Party
from ouropen_emit import Emitter

SLUG = 'wb-amit-g2-wall-a-multiletter'
TAIL_R_MAX = 40
ODD_PRIMES = (3, 5, 7, 11, 13)


def require(cond, msg):
    """Fail loudly even under python -O."""
    if not cond:
        raise RuntimeError(msg)


def tfrac(x):
    """Render a Fraction as an inline LaTeX fraction."""
    x = Fraction(x)
    if x.denominator == 1:
        return str(x.numerator)
    return r'\tfrac{%d}{%d}' % (x.numerator, x.denominator)


def P(p, a, m):
    """Probability that m uniform vectors span F_p^a (eq. P)."""
    if a > m:
        return Fraction(0)
    out = Fraction(1)
    for j in range(a):
        out *= 1 - Fraction(1, p**(m - j))
    return out


def Q(p, r, t):
    """Q_p(r, t) = (1 - p^-t) P_p(r - 1, t) (eq. Q)."""
    return (1 - Fraction(1, p**t)) * P(p, r - 1, t)


def rank_mod_p(rows, p):
    """Rank over F_p of a list of integer row vectors."""
    rows = [list(v) for v in rows]
    rank, col = 0, 0
    ncols = len(rows[0]) if rows else 0
    while rank < len(rows) and col < ncols:
        piv = next((i for i in range(rank, len(rows)) if rows[i][col] % p),
                   None)
        if piv is None:
            col += 1
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][col], p - 2, p)
        rows[rank] = [(v * inv) % p for v in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col] % p:
                c = rows[i][col]
                rows[i] = [(a - c * b) % p for a, b in zip(rows[i], rows[rank])]
        rank += 1
        col += 1
    return rank


def extremal_images(p, r, u):
    """Columns of Gamma(u): (0, u_1..u_{r-1}) and (u_r, 0, ..., 0)."""
    return [(0, ) + tuple(u[:r - 1]), (u[r - 1], ) + (0, ) * (r - 1)]


def rho_extremal(p, r, t):
    """Exact spanning probability rho_t for the extremal map."""
    V = list(itertools.product(range(p), repeat=r))
    good = 0
    for us in itertools.product(V, repeat=t):
        cols = [c for u in us for c in extremal_images(p, r, u)]
        good += rank_mod_p(cols, p) == r
    return Fraction(good, len(V)**t), good, len(V)**t


def quadratic_floor_holds(p, n):
    """Lemma quadratic on every binary/ternary form over F_p."""
    mons = [(i, j) for i in range(n) for j in range(i, n)]
    pts = list(itertools.product(range(p), repeat=n))
    bound = (1 - Fraction(1, p))**2
    checked = 0
    for coef in itertools.product(range(p), repeat=len(mons)):
        vals = [sum(c * v[i] * v[j] for c, (i, j) in zip(coef, mons)) % p
                for v in pts]
        nz = sum(1 for x in vals if x)
        if nz == 0:
            continue
        require(Fraction(nz, len(pts)) >= bound,
                f'quadratic floor fails p={p} n={n} coef={coef}')
        checked += 1
    return checked


# Numbered results of the manuscript and their compared Lean declarations
# (None: checked in Lean only as an internal step of a listed proof).
RESULTS = (
    ('thm:main', ('theorem_T1_cor_W3_1', )),
    ('thm:second', ('theorem_T2_cor_W2_1', )),
    ('thm:sharp', ('theorem_W3', )),
    ('thm:attained', ('theorem_W3_sharp', )),
    ('lem:invariance', ('lemma_N0_1_aut', )),
    ('lem:gamma4', ('lemma_N0_1_mod_gamma4', )),
    ('lem:normalform', ('lemma_N0_2', )),
    ('lem:rankformula', ('lemma_N0_3_invariance', )),
    ('lem:shift', ('lemma_N0_4', )),
    ('lem:greedy', ('lemma_W0_1', )),
    ('thm:jacobi', ('theorem_W0_2', )),
    ('cor:rank3', ('corollary_W0_3', )),
    ('thm:universal', ('theorem_W1', )),
    ('cor:constants', ('corollary_W1_1', )),
    ('lem:quadratic', ('lemma_W3_0', )),
    ('lem:recursion', None),
    ('thm:power', ('theorem_W2', )),
    ('lem:coprime', None),
)


def lean_dir():
    # A verification run stages a read-only Lean copy beside the script; a direct
    # run reads the finding's Lean project in the repo.
    here = pathlib.Path(__file__).resolve().parent
    path = here / 'lean'
    if not path.is_dir():
        path = here.parents[2] / 'findings' / SLUG / 'lean'
    require(path.is_dir(), f'missing {path}')
    return path


def compared_theorems():
    """Theorem names listed in the Lean comparator manifest."""
    here = pathlib.Path(__file__).resolve().parent
    staged = here / 'inputs' / 'lean' / 'comparator.json'
    lean_path = lean_dir() / 'comparator.json'
    path = staged if staged.is_file() else lean_path
    names = json.loads(path.read_text(encoding='utf-8'))['theorem_names']
    if staged.is_file() and lean_path.is_file():
        lean_names = json.loads(lean_path.read_text(encoding='utf-8'))['theorem_names']
        require(names == lean_names, 'inputs/lean/comparator.json drifted from lean/comparator.json')
    return names


def lean_audit():
    """Verify-query count, Sanity declarations, and forbidden tokens."""
    src = lean_dir() / 'AmitWallAMultiletter'
    for f in sorted(src.glob('*.lean')):
        code = re.sub(r'/-.*?-/', '', f.read_text(encoding='utf-8'), flags=re.S)
        code = re.sub(r'--[^\n]*', '', code)
        require(not re.search(r'\bsorry\b', code), f'sorry in {f.name}')
        require('native_decide' not in code, f'native_decide in {f.name}')
    verify = (src / 'Verify.lean').read_text(encoding='utf-8')
    sanity = (src / 'Sanity.lean').read_text(encoding='utf-8')
    query_names = re.findall(r'(?m)^#print axioms\s+(\S+)', verify)
    queries = len(query_names)
    decls = len(re.findall(r'(?m)^(?:theorem|lemma|example)\b', sanity))
    axioms = (src / 'axioms.out').read_text(encoding='utf-8')
    found = set()
    out_names = []
    for line in axioms.splitlines():
        m = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", line)
        if m:
            out_names.append(m.group(1))
            found |= {a.strip() for a in m.group(2).split(',') if a.strip()}
            continue
        m0 = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m0:
            out_names.append(m0.group(1))
    require(out_names == query_names and queries > 0,
            f'axiom transcript names differ from Verify.lean ({len(out_names)} vs {queries})')
    require(found <= {'propext', 'Classical.choice', 'Quot.sound'},
            f'non-standard axioms: {found}')
    return queries, decls


def d16_diagnostic():
    """Exact identity-fibre census on class-3 dihedral group D_16 (order 16)."""
    elems = [(r, s) for r in range(8) for s in range(2)]

    def mul(a, b):
        return ((a[0] + (b[0] if a[1] == 0 else -b[0])) % 8, a[1] ^ b[1])

    def inv(a):
        return ((-a[0] % 8) if a[1] == 0 else a[0], a[1])

    def pow_z(a, n):
        base = inv(a) if n < 0 else a
        out = (0, 0)
        for _ in range(abs(n)):
            out = mul(out, base)
        return out

    def comm(a, b):
        return mul(mul(inv(a), inv(b)), mul(a, b))

    # Independent permutation representation on Z/8Z: i |-> (s * i + r) mod 8.
    perm_elems = [
        tuple((s * i + r) % 8 for i in range(8))
        for r in range(8) for s in (1, -1)
    ]
    perm_id = tuple(range(8))

    def pmul(a, b):
        return tuple(a[b[i]] for i in range(8))

    def pinv(a):
        out = [0] * 8
        for i, v in enumerate(a):
            out[v] = i
        return tuple(out)

    def ppow_z(a, n):
        base = pinv(a) if n < 0 else a
        out = perm_id
        for _ in range(abs(n)):
            out = pmul(out, base)
        return out

    def pcomm(a, b):
        return pmul(pmul(pinv(a), pinv(b)), pmul(a, b))

    exponents = (-2, 0, 1, 2, 4)
    counts = []
    for n in exponents:
        pows = {x: pow_z(x, n) for x in elems}
        good = 0
        for x in elems:
            xn = pows[x]
            for u in elems:
                cxu = comm(x, u)
                pre = mul(xn, cxu)
                for v in elems:
                    cuv_inv = inv(comm(u, v))
                    tail = comm(comm(x, v), v)
                    if mul(mul(pre, cuv_inv), tail) == (0, 0):
                        good += 1
        ppows = {x: ppow_z(x, n) for x in perm_elems}
        pgood = 0
        for x in perm_elems:
            xn = ppows[x]
            for u in perm_elems:
                pre = pmul(xn, pcomm(x, u))
                for v in perm_elems:
                    cuv_inv = pinv(pcomm(u, v))
                    tail = pcomm(pcomm(x, v), v)
                    if pmul(pmul(pre, cuv_inv), tail) == perm_id:
                        pgood += 1
        require(good == pgood,
                f'D16 semidirect vs permutation count mismatch at n={n}: {good} != {pgood}')
        if n % 2 == 1:
            require(good == 16**2, f'D16 odd n={n} fibre {good} != 256')
        else:
            require(good > 16**2, f'D16 even n={n} fibre {good} <= 256')
        counts.append(good)
    require(counts[0] == counts[3],
            f'D16 n=-2 and n=2 fibre mismatch: {counts[0]} != {counts[3]}')
    return len(elems), len(elems)**3, len(elems)**2, len(exponents), min(counts), max(counts)


def u4_class3_check(p):
    """Verify U_4(F_p) has order p^6, class 3, and gamma_3 isomorphic to C_p."""
    def mul(x, y):
        a, b, c, d, e, f = x
        a2, b2, c2, d2, e2, f2 = y
        return (
            (a + a2) % p,
            (b + b2) % p,
            (c + c2) % p,
            (d + d2 + a * b2) % p,
            (e + e2 + b * c2) % p,
            (f + f2 + a * e2 + d * c2) % p,
        )

    def inv(x):
        a, b, c, d, e, f = x
        return (
            (-a) % p,
            (-b) % p,
            (-c) % p,
            (a * b - d) % p,
            (b * c - e) % p,
            (a * e + d * c - a * b * c - f) % p,
        )

    def comm(x, y):
        return mul(mul(inv(x), inv(y)), mul(x, y))

    id_el = (0, 0, 0, 0, 0, 0)
    all_g = list(itertools.product(range(p), repeat=6))
    require(len(all_g) == p**6, f'U4 order mismatch for p={p}')
    for x in all_g:
        require(mul(x, inv(x)) == id_el and mul(inv(x), x) == id_el,
                f'U4 inverse failed at p={p}')

    g2_expected = {
        (0, 0, 0, d, e, f)
        for d in range(p) for e in range(p) for f in range(p)
    }
    g3_expected = {(0, 0, 0, 0, 0, f) for f in range(p)}
    x12 = (1, 0, 0, 0, 0, 0)
    x23 = (0, 1, 0, 0, 0, 0)
    x34 = (0, 0, 1, 0, 0, 0)
    x13 = comm(x12, x23)
    x24 = comm(x23, x34)
    x14 = comm(x13, x34)
    require(x13 == (0, 0, 0, 1, 0, 0), f'U4 [x12,x23] mismatch at p={p}')
    require(x24 == (0, 0, 0, 0, 1, 0), f'U4 [x23,x34] mismatch at p={p}')
    require(x14 == (0, 0, 0, 0, 0, 1), f'U4 [x13,x34] mismatch at p={p}')

    def closure(seeds):
        grp = {id_el}
        queue = [id_el]
        while queue:
            cur = queue.pop()
            for s in seeds:
                for nxt in (mul(cur, s), mul(s, cur)):
                    if nxt not in grp:
                        grp.add(nxt)
                        queue.append(nxt)
        return grp

    require(closure((x13, x24, x14)) == g2_expected,
            f'U4 gamma_2 mismatch at p={p}')
    g3_gens = {comm(x, y) for x in g2_expected for y in all_g}
    g3 = closure(g3_gens)
    require(g3 == g3_expected and len(g3) == p,
            f'U4 gamma_3 mismatch at p={p}')
    for x in g3:
        pw = id_el
        for _ in range(p):
            pw = mul(pw, x)
        require(pw == id_el, f'U4 gamma_3 exponent != p at p={p}')
        for y in all_g:
            require(comm(x, y) == id_el, f'U4 gamma_4 != 1 at p={p}')


def wang_zheng_product_check():
    """Exact verification of the Wang-Zheng (2026) class-3 product example."""
    k_param, n_param = 6, 11
    wz_pairs = 2 * k_param
    wz_arity = 4 * k_param
    wz_exp = wz_arity - 1
    dim_d = 4 * k_param + n_param
    dim_k = 2 * k_param * n_param
    dim_w = math.comb(dim_d, 2) - dim_k
    wz_log_order = dim_d + dim_w
    require((dim_d, dim_k, dim_w, wz_log_order) == (35, 132, 463, 498),
            'Wang-Zheng dimension mismatch')
    prefactor_exp = (wz_arity * dim_w + 2 * sum(range(1, k_param + 1)) +
                     wz_pairs**2)
    require(prefactor_exp == 11298, 'Wang-Zheng prefactor exponent mismatch')
    shift_sum = sum(2 * j for j in range(1, wz_pairs + 1))
    require(prefactor_exp + shift_sum == wz_exp * wz_log_order,
            'Wang-Zheng fibre exponent balance mismatch')

    # Normalization of w = prod_{j=1}^{12} [x_{2j-1}, x_{2j}] in F_24:
    # x = x_1, z_1 = x_2, (u_i, v_i) = (x_{2i+1}, x_{2i+2}) for 1 <= i <= 11.
    wz_q1 = wz_pairs - 1
    require(1 + 2 * wz_q1 + 1 == wz_arity, 'normalization arity mismatch')
    require(wz_q1 >= 3 and wz_q1 >= 3 - 1,
            'Wang-Zheng word fails pair thresholds at r = 3')

    alphas = {}
    for p in (2, ) + ODD_PRIMES:
        alpha = Fraction(1)
        for j in range(1, wz_pairs + 1):
            alpha *= 1 - Fraction(1, p**(2 * j))
        require(0 < alpha < 1 - Fraction(1, p**2) < 1,
                f'Wang-Zheng ratio bound fails at p={p}')
        alphas[p] = alpha

    for p in (2, 3):
        u4_class3_check(p)

    # Exact commutator distribution on D_16 inside C_4 = <r^2> and 12-fold convolution.
    elems = [(r, s) for r in range(8) for s in range(2)]

    def mul(a, b):
        return ((a[0] + (b[0] if a[1] == 0 else -b[0])) % 8, a[1] ^ b[1])

    def inv(a):
        return ((-a[0] % 8) if a[1] == 0 else a[0], a[1])

    def comm(a, b):
        return mul(mul(inv(a), inv(b)), mul(a, b))

    comm_counts = {0: 0, 2: 0, 4: 0, 6: 0}
    for x in elems:
        for y in elems:
            c = comm(x, y)
            require(c[1] == 0 and c[0] in comm_counts,
                    f'unexpected D16 commutator {c}')
            comm_counts[c[0]] += 1
    dist = {k: Fraction(v, len(elems)**2) for k, v in comm_counts.items()}
    conv = {0: Fraction(1), 2: Fraction(0), 4: Fraction(0), 6: Fraction(0)}
    for _ in range(wz_pairs):
        nxt = {0: Fraction(0), 2: Fraction(0), 4: Fraction(0), 6: Fraction(0)}
        for a, pa in conv.items():
            for b, pb in dist.items():
                nxt[(a + b) % 8] += pa * pb
        conv = nxt
    wz_d16_factor = len(elems) * conv[0]
    require(wz_d16_factor == Fraction(4) + Fraction(3, 2**22),
            f'D16 12-commutator factor mismatch: {wz_d16_factor}')

    wz_d16_m = 0
    ratio_iter = wz_d16_factor**3
    while ratio_iter >= 1:
        wz_d16_m += 1
        ratio_iter *= alphas[2]
    require(wz_d16_m >= 1, 'D16 minimal power m must be positive')
    ratio_prev = alphas[2]**(wz_d16_m - 1) * wz_d16_factor**3
    ratio_m = alphas[2]**wz_d16_m * wz_d16_factor**3
    require(ratio_m == ratio_iter,
            'D16 iterative and direct product ratio mismatch')
    require(ratio_prev > 1,
            f'D16 product ratio at m={wz_d16_m - 1} unexpectedly <= 1')
    require(ratio_m < 1,
            f'D16 product ratio at m={wz_d16_m} not < 1')
    wz_d16_ratio_ub = Fraction(
        ratio_m.numerator * 100 // ratio_m.denominator + 1, 100)
    require(ratio_m < wz_d16_ratio_ub < 1,
            f'D16 ratio ceiling invalid: {ratio_m} vs {wz_d16_ratio_ub}')
    return (wz_log_order, wz_pairs, wz_arity, wz_exp, wz_q1, wz_d16_factor,
            wz_d16_m, wz_d16_ratio_ub)


def companion_23_2_check():
    """Verify companion Section 23.2 Burnside union bound and binary rank-2 floor."""
    for p in (2, ) + ODD_PRIMES:
        for r in range(1, 13):
            proj = Fraction(p**r - 1, p - 1)
            ub_rp1 = 1 - proj * Fraction(1, p**(r + 1))
            require(p * ub_rp1 >= 1,
                    f'companion 23.2 q1=r+1 fails p={p} r={r}')
            ub_r = 1 - proj * Fraction(1, p**r)
            if p >= 3:
                require(p * ub_r >= 1,
                        f'companion 23.2 odd q1=r fails p={p} r={r}')
            elif r >= 2:
                require(p * ub_r < 1,
                        f'companion 23.2 binary q1=r unexpectedly >= 1 at r={r}')
            if r >= 2:
                ub_rm1 = 1 - proj * Fraction(1, p**(r - 1))
                require(ub_rm1 < 0,
                        f'companion 23.2 q1=r-1 not negative p={p} r={r}')

    min_rho2 = None
    checked = 0
    for d1 in range(1, 8):
        for d2 in range(d1, 8):
            for d3 in range(d2, 8):
                for h in range(d3, d1 + d2 + 1):
                    rho1 = (1 - Fraction(1, 2**d1) - Fraction(1, 2**d2) -
                            Fraction(1, 2**d3) + Fraction(2, 2**h))
                    if rho1 == 0:
                        continue
                    rho2 = (1 - Fraction(1, 2**(2 * d1)) -
                            Fraction(1, 2**(2 * d2)) -
                            Fraction(1, 2**(2 * d3)) +
                            Fraction(2, 2**(2 * h)))
                    min_rho2 = rho2 if min_rho2 is None else min(min_rho2, rho2)
                    checked += 1
    require(checked == 191 and min_rho2 == Fraction(9, 16),
            f'companion 23.2 binary rank-2 check mismatch: {checked}, {min_rho2}')
    return min_rho2


def main():
    e = Emitter()

    # Witness program of the introduction: p = 2, r = 3, t = 2.
    V = list(itertools.product((0, 1), repeat=3))
    good = 0
    for a, b in itertools.product(V, V):
        top = a[2] or b[2]
        low = (a[0] * b[1] - a[1] * b[0]) % 2
        good += bool(top and low)
    rho, good_rank, total = rho_extremal(2, 3, 2)
    require(good == good_rank, 'witness program disagrees with rank count')
    require(rho == Q(2, 3, 2), 'witness probability differs from Q_2(3,2)')
    e.emit('witness_good', good, note='Spanning pairs for p=2, r=3, t=2')
    e.emit('witness_total', total, note='All pairs in (F_2^3)^2')
    e.emit('q232', Q(2, 3, 2), tex=tfrac(Q(2, 3, 2)), note='Q_2(3,2)')

    # Sharpness theorem: rho_t(extremal) = Q_p(r,t) on small cases.
    cases = 0
    for p, r, t in itertools.product((2, 3), (2, 3), (1, 2, 3)):
        if p**(r * t) > 3**9:
            continue
        rho, _, _ = rho_extremal(p, r, t)
        require(rho == Q(p, r, t), f'sharpness fails p={p} r={r} t={t}')
        cases += 1
    e.emit('sharp_cases', cases, note='Brute-force (p,r,t) sharpness cases',
           auxiliary=True)

    # Recursion (eq. Prec) and Lemma recursion for Q_p.
    for p in (2, 3, 5):
        for a in range(1, 8):
            for m in range(1, 10):
                lhs = P(p, a, m)
                rhs = (Fraction(1, p**a) * P(p, a, m - 1) +
                       (1 - Fraction(1, p**a)) * P(p, a - 1, m - 1))
                require(lhs == rhs, f'eq Prec fails p={p} a={a} m={m}')
        for r in range(2, 9):
            for t in range(max(r - 1, 2), 12):
                rhs = (Fraction(1, p**r) * Q(p, r, t - 1) +
                       (1 - Fraction(1, p**r)) * Q(p, r - 1, t - 1) +
                       (1 - Fraction(1, p))**2 * Fraction(1, p**(t - 1)) *
                       P(p, r - 2, t - 1))
                require(Q(p, r, t) == rhs,
                        f'Lemma recursion fails p={p} r={r} t={t}')

    # Lemma quadratic, exhaustively for tiny (p, n).
    quad = sum(quadratic_floor_holds(p, n) for p, n in ((2, 2), (2, 3),
                                                        (3, 2), (3, 3)))
    e.emit('quad_forms', quad, note='Nonzero quadratic forms checked',
           auxiliary=True)

    # Corollary constants.
    p211, p222, p233 = P(2, 1, 1), P(2, 2, 2), P(2, 3, 3)
    # For r >= 4, sum_{j=4}^{r} 2^-j = 1/8 - 2^-r < 1/8.
    seven_eighths = 1 - Fraction(1, 8)
    for r in range(4, TAIL_R_MAX + 1):
        tail = sum(Fraction(1, 2**j) for j in range(4, r + 1))
        require(tail == Fraction(1, 8) - Fraction(1, 2**r), 'tail sum')
    p2_floor = p233 * seven_eighths
    for r in range(1, TAIL_R_MAX + 1):
        require(P(2, r, r) > p2_floor, f'P_2(r,r) floor fails r={r}')
    require(p2_floor > Fraction(1, 4), 'p2_floor <= 1/4')
    odd_floor = 1 - Fraction(1, 3) - Fraction(1, 9)
    for p in ODD_PRIMES:
        lead = Fraction(p * p - p - 1, p * p)
        require(lead >= odd_floor > Fraction(1, p), f'odd floor p={p}')
        for r in range(1, 21):
            require(P(p, r, r) > lead, f'P_p(r,r) floor fails p={p} r={r}')
    for key, val, note in (
        ('p211', p211, 'P_2(1,1)'),
        ('p222', p222, 'P_2(2,2)'),
        ('p233', p233, 'P_2(3,3)'),
        ('seven_eighths', seven_eighths, '1 - sum_{j>=4} 2^-j'),
        ('p2_floor', p2_floor, 'Uniform floor for P_2(r,r)'),
        ('odd_floor', odd_floor, '(p^2-p-1)/p^2 at p = 3'),
    ):
        e.emit(key, val, tex=tfrac(val), note=note)

    # Theorem 2 (T1), rank r >= 3.
    t1_r3 = 4 * Q(2, 3, 2)
    q2_floor = seven_eighths * p2_floor
    for r in range(4, TAIL_R_MAX + 1):
        require(Q(2, r, r - 1) > q2_floor, f'Q_2(r,r-1) floor fails r={r}')
    t1_r4 = 4 * q2_floor
    eight_ninths = 1 - Fraction(1, 9)
    q_odd_floor = eight_ninths * odd_floor
    t1_odd = 27 * q_odd_floor
    for p in ODD_PRIMES:
        for r in range(3, 21):
            require(Q(p, r, r - 1) > q_odd_floor, f'odd Q floor p={p} r={r}')
            require(p**3 * Q(p, r, r - 1) > 1, f'Theorem 2, odd p={p} r={r}')
    require(min(t1_r3, t1_r4, t1_odd) > 1, 'Theorem 2 constant <= 1')

    # Theorem 3 (T2), positive rank r >= 1.
    t2_d3 = 4 * p2_floor
    t2_d2 = 4 * p222
    require(2 * p211 == 1, '2 P_2(1,1) != 1')
    require(min(t2_d3, t2_d2) > 1, 'Theorem 3 constant <= 1')
    for key, val, note in (
        ('t1_r3', t1_r3, '4 Q_2(3,2)'),
        ('q2_floor', q2_floor, 'Floor for Q_2(r,r-1), r >= 4'),
        ('t1_r4', t1_r4, '4 times q2_floor'),
        ('eight_ninths', eight_ninths, '1 - 3^-2'),
        ('q_odd_floor', q_odd_floor, 'Floor for Q_p(r,r-1), p odd, r >= 3'),
        ('t1_odd', t1_odd, '27 times q_odd_floor'),
        ('t2_d3', t2_d3, '4 times p2_floor'),
        ('t2_d2', t2_d2, '4 P_2(2,2)'),
    ):
        e.emit(key, val, tex=tfrac(val), note=note)

    names = compared_theorems()
    require(len(names) == len(set(names)), 'duplicate comparator names')
    e.emit('compared_total', len(names),
           note='Theorems listed in lean/comparator.json')
    mapped = [d for _, ds in RESULTS if ds for d in ds]
    require(sorted(f'AmitWallAMultiletter.{d}' for d in mapped) ==
            sorted(names), 'Table tab:lean differs from comparator.json')
    e.emit('numbered_total', len(RESULTS), note='Numbered results')
    e.emit('numbered_lean', sum(1 for _, ds in RESULTS if ds),
           note='Numbered results with a compared Lean declaration')
    queries, decls = lean_audit()
    e.emit('verify_queries', queries, note='#print axioms in Verify.lean')
    e.emit('sanity_decls', decls, note='Declarations in Sanity.lean')
    d16_n, d16_triples, d16_thr, d16_exps, d16_min, d16_max = d16_diagnostic()
    e.emit('d16_order', d16_n, note='Order of class-3 dihedral group D_16')
    e.emit('d16_triples', d16_triples, note='All triples in D_16^3',
           auxiliary=True)
    e.emit('d16_threshold', d16_thr, note='Amit threshold |D_16|^2 = 256')
    e.emit('d16_exponents', d16_exps,
           note='Number of signed exponents checked on D_16', auxiliary=True)
    e.emit('d16_min_fibre', d16_min,
           note='Minimum identity-fibre size on D_16 across checked exponents')
    e.emit('d16_max_fibre', d16_max,
           note='Maximum identity-fibre size on D_16 across checked exponents')

    (wz_log_order, wz_pairs, wz_arity, wz_exp, wz_q1, wz_d16_factor,
     wz_d16_m, wz_d16_ratio_ub) = wang_zheng_product_check()
    comp_rho2_floor = companion_23_2_check()
    e.emit('wz_log_order', wz_log_order,
           note='Log base p of Wang-Zheng (2026) class-2 p-group order')
    e.emit('wz_pairs', wz_pairs,
           note='Number of disjoint commutators in Wang-Zheng (2026) word')
    e.emit('wz_arity', wz_arity,
           note='Arity of Wang-Zheng (2026) word in F_24')
    e.emit('wz_exp', wz_exp,
           note='Threshold exponent k - 1 = 23 for Wang-Zheng (2026) word')
    e.emit('wz_q1', wz_q1,
           note='Unit commutator pairs in normalization of Wang-Zheng word')
    e.emit('wz_d16_factor', wz_d16_factor, tex=tfrac(wz_d16_factor),
           note='Exact ratio N_{w,D_16}(1) / |D_16|^23 for 12-commutator word')
    e.emit('wz_d16_m', wz_d16_m,
           note='Minimal power m for G_0^m x D_16^3 nonidentity ratio < 1')
    e.emit('wz_d16_ratio_ub', wz_d16_ratio_ub, tex=tfrac(wz_d16_ratio_ub),
           note='Exact rational ceiling for G_0^12 x D_16^3 nonidentity ratio')
    e.emit('comp_rho2_floor', comp_rho2_floor, tex=tfrac(comp_rho2_floor),
           note='Companion Section 23.2 binary rank-2 lower bound on rho_2')

    e.check('all_constants_exceed_one', True,
            'Every Table tab:cases bound exceeds or equals 1')
    e.check('wz_product_counterexample', True,
            'Wang-Zheng direct product refutes nonidentity extension at r=3')
    e.check('companion_23_2_comparison', True,
            'Companion Section 23.2 union bound and binary rank-2 floor checked')
    e.save()


if __name__ == '__main__':
    main()
