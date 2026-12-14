#!/usr/bin/env python3
"""
Zero-float exact-Q verification suite for:
  "Complete Classification of Xingzhi Zhan's Hadamard Product Norm Conjecture"

Uses ONLY Python stdlib exact integers and fractions.Fraction.
Zero float literals, zero float calls, zero floating-point/transcendental imports.
"""
from fractions import Fraction
import sys


# ---------------------------------------------------------------------------
# Pure exact-integer and exact-rational linear algebra primitives
# ---------------------------------------------------------------------------

def iroot_floor(n: int, k: int) -> int:
    """Exact floor(n^(1/k)) for nonnegative integer n and positive integer k."""
    assert n >= 0 and k >= 1
    if n == 0:
        return 0
    if k == 1:
        return n
    # Initial upper bound via bit length
    bits = (n.bit_length() + k - 1) // k
    x = 1 << bits
    while True:
        x_next = ((k - 1) * x + n // (x ** (k - 1))) // k
        if x_next >= x:
            break
        x = x_next
    while (x + 1) ** k <= n:
        x += 1
    while x ** k > n:
        x -= 1
    return x


def rational_kth_root_bounds(q: Fraction, k: int, scale_exp: int = 24) -> tuple[Fraction, Fraction]:
    """
    Given q >= 0 in Q and integer k >= 1, return exact rationals (lo, hi) such that:
        lo >= 0,  lo^k <= q <= hi^k,  and  hi - lo <= 1 / 10^scale_exp.
    """
    assert q >= 0 and k >= 1
    if q == 0:
        return Fraction(0), Fraction(0)
    S = 10 ** scale_exp
    # Find floor((q * S^k)^(1/k)) = floor((num * S^k // den)^(1/k))
    num_scaled = q.numerator * (S ** k)
    den = q.denominator
    floor_val = num_scaled // den
    ceil_val = (num_scaled + den - 1) // den
    a = iroot_floor(floor_val, k)
    b = iroot_floor(ceil_val, k)
    if b ** k < ceil_val:
        b += 1
    lo = Fraction(a, S)
    hi = Fraction(b, S)
    assert lo ** k <= q <= hi ** k
    return lo, hi


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m = len(A)
    p = len(B)
    n = len(B[0])
    return [
        [sum((A[i][k] * B[k][j] for k in range(p)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def mat_T(A: list[list[Fraction]]) -> list[list[Fraction]]:
    m = len(A)
    n = len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def mat_had(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_abs(A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[abs(x) for x in row] for row in A]


def mat_eye(n: int) -> list[list[Fraction]]:
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_pow(A: list[list[Fraction]], m: int) -> list[list[Fraction]]:
    n = len(A)
    res = mat_eye(n)
    base = [row[:] for row in A]
    e = m
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def mat_trace(A: list[list[Fraction]]) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def mat_det(A: list[list[Fraction]]) -> Fraction:
    """Exact Gaussian elimination determinant over Q."""
    n = len(A)
    M = [row[:] for row in A]
    sign = Fraction(1)
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            M[col], M[pivot] = M[pivot], M[col]
            sign = -sign
        pv = M[col][col]
        for r in range(col + 1, n):
            factor = M[r][col] / pv
            for c in range(col, n):
                M[r][c] -= factor * M[col][c]
    det = sign
    for i in range(n):
        det *= M[i][i]
    return det


def charpoly_coeffs(A: list[list[Fraction]]) -> list[Fraction]:
    """
    Exact characteristic polynomial det(t I - A) = sum_{k=0}^n c[k] t^k
    via Faddeev-LeVerrier over Q.
    """
    n = len(A)
    c = [Fraction(0)] * (n + 1)
    c[n] = Fraction(1)
    B = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for k in range(1, n + 1):
        if k == 1:
            M = [row[:] for row in A]
        else:
            # M = A * B
            M = mat_mul(A, B)
        ck = -mat_trace(M) / Fraction(k)
        c[n - k] = ck
        B = [
            [M[i][j] + (ck if i == j else Fraction(0)) for j in range(n)]
            for i in range(n)
        ]
    return c


def poly_eval(coeffs: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def bisect_root(coeffs: list[Fraction], lo: Fraction, hi: Fraction, steps: int = 80) -> tuple[Fraction, Fraction]:
    """Exact rational bisection of a simple root bracketed by lo < hi with opposite signs."""
    flo = poly_eval(coeffs, lo)
    fhi = poly_eval(coeffs, hi)
    assert flo * fhi < 0, f"Invalid bracket: f({lo})={flo}, f({hi})={fhi}"
    a, b, fa = lo, hi, flo
    for _ in range(steps):
        mid = (a + b) / 2
        fm = poly_eval(coeffs, mid)
        if fm == 0:
            return mid, mid
        if fa * fm < 0:
            b = mid
        else:
            a, fa = mid, fm
    return a, b


def comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= (n - k + i)
        den *= i
    return num // den


def frac_to_dec(q: Fraction, digits: int = 12) -> str:
    sign = "-" if q < 0 else ""
    q = abs(q)
    scale = 10 ** digits
    val = (q.numerator * scale) // q.denominator
    int_part = val // scale
    frac_part = val % scale
    return f"{sign}{int_part}.{frac_part:0{digits}d}"


# ---------------------------------------------------------------------------
# Certificate C1: Signed 3x3 {0, +-1} witness X_sign
# ---------------------------------------------------------------------------

def verify_C1() -> None:
    X = [
        [Fraction(0), Fraction(1), Fraction(-1)],
        [Fraction(1), Fraction(-1), Fraction(0)],
        [Fraction(-1), Fraction(0), Fraction(1)],
    ]
    A = X
    B = mat_abs(X)
    C = mat_had(A, B)
    M1 = mat_mul(C, mat_T(C))
    M2 = mat_mul(mat_had(A, A), mat_T(mat_had(B, B)))

    # Exact characteristic polynomials: t(t-3)^2 = t^3 - 6t^2 + 9t, (t-4)(t-1)^2 = t^3 - 6t^2 + 9t - 4
    cp1 = charpoly_coeffs(M1)
    cp2 = charpoly_coeffs(M2)
    assert cp1 == [Fraction(0), Fraction(9), Fraction(-6), Fraction(1)]
    assert cp2 == [Fraction(-4), Fraction(9), Fraction(-6), Fraction(1)]

    # Exact eigenvalues: M1 -> (3, 3, 0), M2 -> (4, 1, 1)
    assert poly_eval(cp1, Fraction(3)) == 0 and poly_eval(cp1, Fraction(0)) == 0
    assert poly_eval(cp2, Fraction(4)) == 0 and poly_eval(cp2, Fraction(1)) == 0

    # Ky Fan 2-norm: ||M1||_(2) = 6 > 5 = ||M2||_(2)
    kf1 = Fraction(3 + 3)
    kf2 = Fraction(4 + 1)
    assert kf1 == Fraction(6) and kf2 == Fraction(5) and kf1 > kf2

    # Exact Schatten p=3/2 violation:
    # (||M1||_{3/2}^{3/2})^2 = (2 * 3^(3/2))^2 = 4 * 27 = 108
    # (||M2||_{3/2}^{3/2})^2 = (4^(3/2) + 1 + 1)^2 = (8 + 2)^2 = 100
    lhs_sq = Fraction(4 * 27)
    rhs_sq = Fraction((8 + 2) ** 2)
    assert lhs_sq == Fraction(108) and rhs_sq == Fraction(100) and lhs_sq > rhs_sq
    assert lhs_sq / rhs_sq == Fraction(27, 25)

    # Exact separation of m=2 vs m=3 equality sets:
    tr1_2 = mat_trace(mat_pow(M1, 2))
    tr2_2 = mat_trace(mat_pow(M2, 2))
    tr1_3 = mat_trace(mat_pow(M1, 3))
    tr2_3 = mat_trace(mat_pow(M2, 3))
    assert tr1_2 == Fraction(18) and tr2_2 == Fraction(18)
    assert tr1_3 == Fraction(54) and tr2_3 == Fraction(66) and tr1_3 < tr2_3

    print("C1_PASS: X_sign 3x3 {0,+-1}: KF2 6/5, Schatten-3/2 ratio^3 = 27/25, m=2 eq (18=18) vs m=3 strict (54<66)")


# ---------------------------------------------------------------------------
# Certificate C2: Nonnegative 3x3 {0,1} Ky Fan 2-norm witness (R0, S0)
# ---------------------------------------------------------------------------

def verify_C2() -> None:
    R0 = [
        [Fraction(0), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(1), Fraction(0)],
    ]
    S0 = [
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(0)],
    ]
    C0 = mat_had(R0, S0)
    M1 = mat_mul(C0, mat_T(C0))
    U0 = mat_had(R0, R0)
    V0 = mat_had(S0, S0)
    M2 = mat_mul(U0, mat_T(V0))
    G2 = mat_mul(M2, mat_T(M2))

    # M1 charpoly: t(t-1)(t-3) = t^3 - 4t^2 + 3t -> singular values (3, 1, 0), KF2 = 4
    cp1 = charpoly_coeffs(M1)
    assert cp1 == [Fraction(0), Fraction(3), Fraction(-4), Fraction(1)]

    # M2 determinant = 1, G2 = M2 M2^T charpoly: p(t) = t^3 - 11 t^2 + 7 t - 1
    assert mat_det(M2) == Fraction(1)
    cpG2 = charpoly_coeffs(G2)
    assert cpG2 == [Fraction(-1), Fraction(7), Fraction(-11), Fraction(1)]

    # Exact IVT sign changes isolating all 3 roots sigma_3^2 < sigma_2^2 < sigma_1^2:
    # p(0) = -1 < 0, p(81/400) < 0, p(1/4) = +5/64 > 0, p(1) = -4 < 0, p(11) = +76 > 0
    p0 = poly_eval(cpG2, Fraction(0))
    p_lo = poly_eval(cpG2, Fraction(81, 400))
    p_qtr = poly_eval(cpG2, Fraction(1, 4))
    p_one = poly_eval(cpG2, Fraction(1))
    p_11 = poly_eval(cpG2, Fraction(11))
    assert p0 == Fraction(-1) and p0 < 0
    assert p_lo == Fraction(-1616959, 64000000) and p_lo < 0
    assert p_qtr == Fraction(5, 64) and p_qtr > 0
    assert p_one == Fraction(-4) and p_one < 0
    assert p_11 == Fraction(76) and p_11 > 0

    # Thus sigma_3^2 in (81/400, 1/4) => sigma_3 > 9/20.
    # Since g(x) = 11 - x^2 + 2/x is strictly decreasing for x > 0:
    # (sigma_1 + sigma_2)^2 = 11 - sigma_3^2 + 2/sigma_3 < g(9/20) = 54871/3600 < 57600/3600 = 16 = 4^2.
    g_bound = Fraction(11) - Fraction(81, 400) + Fraction(40, 9)
    assert g_bound == Fraction(54871, 3600)
    margin_sq = Fraction(16) - g_bound
    assert margin_sq == Fraction(2729, 3600) and margin_sq > 0

    # Also compute tight rational brackets for sigma_1, sigma_2, sigma_3
    r3_lo, r3_hi = bisect_root(cpG2, Fraction(81, 400), Fraction(1, 4), steps=60)
    r2_lo, r2_hi = bisect_root(cpG2, Fraction(1, 4), Fraction(1), steps=60)
    r1_lo, r1_hi = bisect_root(cpG2, Fraction(1), Fraction(11), steps=60)
    s1_lo, s1_hi = rational_kth_root_bounds(r1_lo, 2, 16)[0], rational_kth_root_bounds(r1_hi, 2, 16)[1]
    s2_lo, s2_hi = rational_kth_root_bounds(r2_lo, 2, 16)[0], rational_kth_root_bounds(r2_hi, 2, 16)[1]
    kf2_hi = s1_hi + s2_hi
    assert kf2_hi < Fraction(4)
    print(
        f"C2_PASS: Nonneg 3x3 {{0,1}}: (s1+s2)^2 < 54871/3600 < 16 (sq-margin 2729/3600); "
        f"s1+s2 in [{frac_to_dec(s1_lo + s2_lo, 9)}, {frac_to_dec(kf2_hi, 9)}]"
    )


# ---------------------------------------------------------------------------
# Certificate C3: Path-bidiagonal family X_d exact algebraic identities (d=2..6)
# ---------------------------------------------------------------------------

def build_path_Xd(d: int) -> list[list[Fraction]]:
    n = d + 1
    X = [[Fraction(0) for _ in range(d)] for _ in range(n)]
    for j in range(d):
        X[j][j] = Fraction(1)
        X[j + 1][j] = Fraction(1)
    return X


def verify_C3() -> None:
    for d in range(2, 7):
        n = d + 1
        Xd = build_path_Xd(d)
        M1 = mat_mul(Xd, mat_T(Xd))

        # Verify (M1^j)_{0, d} = 0 for 0 <= j <= d-1, and (M1^d)_{0, d} = 1
        P = mat_eye(n)
        for j in range(d):
            assert P[0][d] == Fraction(0), f"d={d}, j={j}: expected 0, got {P[0][d]}"
            P = mat_mul(P, M1)
        assert P[0][d] == Fraction(1), f"d={d}: expected (M1^d)_{{0,d}}=1, got {P[0][d]}"

        # Verify det(M1 + s I) = sum_{r=1}^{d+1} C(d+r, 2r-1) s^r at d+2 integer points s=0..d+1
        # and verify the (0, d)-minor of (M1 + s I) equals +1 at every s
        for s_int in range(0, d + 2):
            s = Fraction(s_int)
            Ms = [
                [M1[i][j] + (s if i == j else Fraction(0)) for j in range(n)]
                for i in range(n)
            ]
            det_exact = mat_det(Ms)
            det_formula = sum(
                (Fraction(comb(d + r, 2 * r - 1)) * (s ** r) for r in range(1, d + 2)),
                Fraction(0),
            )
            assert det_exact == det_formula, f"d={d}, s={s_int}: {det_exact} != {det_formula}"
            # (0, d)-minor: delete row 0 and col d
            sub = [[Ms[i][j] for j in range(n) if j != d] for i in range(1, n)]
            assert mat_det(sub) == Fraction(1), f"d={d}, s={s_int}: minor != 1"

    print("C3_PASS: Path-bidiagonal X_d (d=2..6): (M1^j)_{1,d+1}=0 (j<d), =1 (j=d), minor=1, det=sum C(d+r,2r-1) s^r")


# ---------------------------------------------------------------------------
# Certificate C4: Concrete nonnegative rational Schatten-p counterexamples
#                 for d = 2, 3, 4, 5 at p = d - 1/2 in {3/2, 5/2, 7/2, 9/2}
# ---------------------------------------------------------------------------

def isolate_distinct_roots_pos(cp: list[Fraction], n_roots: int, upper: Fraction) -> list[tuple[Fraction, Fraction]]:
    """
    Find n_roots disjoint rational sign-change brackets in [0, upper] for a polynomial
    with n_roots distinct real roots (including possibly 0).
    Uses adaptive uniform grid refinement until all n_roots roots are cleanly isolated.
    """
    brackets: list[tuple[Fraction, Fraction]] = []
    # Check exact root at 0
    rem_cp = cp[:]
    if rem_cp[0] == 0:
        brackets.append((Fraction(0), Fraction(0)))
        rem_cp = rem_cp[1:]
    target = n_roots - len(brackets)
    # Refine grid until we find `target` sign changes in (0, upper]
    N = 32
    while True:
        found: list[tuple[Fraction, Fraction]] = []
        # Include very small left probe near 0 for tiny roots
        grid = [Fraction(1, 10 ** 12)] + [upper * Fraction(k, N) for k in range(1, N + 1)]
        # Also add logarithmic-like probes near 0 for small eigenvalues
        small_pts = [Fraction(1, 10 ** e) for e in range(11, 0, -1)]
        pts = sorted(set([Fraction(0)] + small_pts + grid))
        vals = [poly_eval(rem_cp, x) for x in pts]
        for i in range(len(pts) - 1):
            if vals[i] == 0:
                found.append((pts[i], pts[i]))
            elif vals[i] * vals[i + 1] < 0:
                found.append((pts[i], pts[i + 1]))
        if vals[-1] == 0:
            found.append((pts[-1], pts[-1]))
        if len(found) == target:
            return brackets + found
        N *= 2
        assert N <= 8192, f"Failed to isolate {target} roots (found {len(found)})"


def verify_C4() -> None:
    # (d, p_num, p_den, t_frac, scale_exp, bisect_steps)
    cases = [
        (2, 3, 2, Fraction(3, 5), 20, 75),
        (3, 5, 2, Fraction(1, 2), 24, 90),
        (4, 7, 2, Fraction(1, 4), 28, 105),
        (5, 9, 2, Fraction(1, 5), 32, 120),
    ]
    for d, p_num, p_den, t_q, scale_exp, bsteps in cases:
        assert p_den == 2 and p_num == 2 * d - 1
        n = d + 1
        Xd = build_path_Xd(d)
        # Build R_d(t) = [X_d | t e_1], S_d(t) = [X_d | t e_{d+1}]
        Rd = [Xd[i][:] + [t_q if i == 0 else Fraction(0)] for i in range(n)]
        Sd = [Xd[i][:] + [t_q if i == d else Fraction(0)] for i in range(n)]
        # Verify entrywise nonnegativity
        assert all(x >= 0 for row in Rd for x in row)
        assert all(x >= 0 for row in Sd for x in row)

        C = mat_had(Rd, Sd)
        M1 = mat_mul(C, mat_T(C))
        M2 = mat_mul(mat_had(Rd, Rd), mat_T(mat_had(Sd, Sd)))
        G1 = mat_mul(M1, mat_T(M1))
        G2 = mat_mul(M2, mat_T(M2))

        # Check M2 = M1 + t^4 E_{0, d}
        for i in range(n):
            for j in range(n):
                expected = M1[i][j] + (t_q ** 4 if (i == 0 and j == d) else Fraction(0))
                assert M2[i][j] == expected

        cp1 = charpoly_coeffs(G1)
        cp2 = charpoly_coeffs(G2)
        tr1 = mat_trace(G1)
        tr2 = mat_trace(G2)

        # Isolate and bisect all n eigenvalues of G1 and G2
        # All eigenvalues lie in [0, 17] since ||M1||_inf < 4 => ||M1^2||_inf < 16
        upper = Fraction(18)
        b1 = isolate_distinct_roots_pos(cp1, n, upper)
        b2 = isolate_distinct_roots_pos(cp2, n, upper)
        assert len(b1) == n and len(b2) == n

        r1 = [bisect_root(cp1, lo, hi, steps=bsteps) if lo < hi else (lo, hi) for lo, hi in b1]
        r2 = [bisect_root(cp2, lo, hi, steps=bsteps) if lo < hi else (lo, hi) for lo, hi in b2]

        # Sanity: sum of intervals contains exact trace
        assert sum((a for a, _ in r1), Fraction(0)) <= tr1 <= sum((b for _, b in r1), Fraction(0))
        assert sum((a for a, _ in r2), Fraction(0)) <= tr2 <= sum((b for _, b in r2), Fraction(0))

        # Compute rigorous lower bound on ||M1||_p^p = sum mu_k^(p/2) = sum (mu_k^(1/4))^(2d-1)
        # and rigorous upper bound on ||M2||_p^p
        norm1_p_lo = Fraction(0)
        for lo, _ in r1:
            q4_lo, _ = rational_kth_root_bounds(lo, 4, scale_exp)
            norm1_p_lo += q4_lo ** p_num

        norm2_p_hi = Fraction(0)
        for _, hi in r2:
            _, q4_hi = rational_kth_root_bounds(hi, 4, scale_exp)
            norm2_p_hi += q4_hi ** p_num

        gap = norm1_p_lo - norm2_p_hi
        assert gap > 0, f"d={d}, p={p_num}/2: gap={gap} <= 0"
        print(
            f"C4_PASS (d={d}, n={n}, p={p_num}/2, t={t_q}): "
            f"||M1||_p^p >= {frac_to_dec(norm1_p_lo, 10)} > {frac_to_dec(norm2_p_hi, 10)} >= ||M2||_p^p "
            f"(gap > {frac_to_dec(gap, 11)})"
        )


# ---------------------------------------------------------------------------
# Certificate C5: Exact integer tensor-power Ky Fan blowup for X_sign^{otimes r}
# ---------------------------------------------------------------------------

def verify_C5() -> None:
    # M1(X_sign) eigenvalues: (3, 3, 0) => M1^{otimes r} has 2^r copies of 3^r, rest 0 => ||M1||_(2^r) = 6^r
    # M2(X_sign) eigenvalues: (4, 1, 1) => M2^{otimes r} has C(r, j) * 2^j copies of 4^{r-j} for j=0..r
    prev_ratio = Fraction(1)
    for r in range(1, 9):
        k = 2 ** r
        num = 6 ** r
        # Compute exact sum of top k eigenvalues of M2^{otimes r}
        rem = k
        den = 0
        for j in range(r + 1):
            mult = comb(r, j) * (2 ** j)
            val = 4 ** (r - j)
            take = min(rem, mult)
            den += take * val
            rem -= take
            if rem == 0:
                break
        assert rem == 0
        ratio = Fraction(num, den)
        assert ratio > prev_ratio, f"r={r}: ratio did not strictly increase"
        prev_ratio = ratio
        # Verify rigorous Holder lower bound: ratio >= (27/25)^(r/3) <=> num^3 * 25^r >= den^3 * 27^r
        assert (num ** 3) * (25 ** r) >= (den ** 3) * (27 ** r)
        if r in (1, 2, 4, 8):
            print(f"C5_CHECK (r={r}, n={3**r}, k={k}): exact ratio = {ratio.numerator}/{ratio.denominator} (~{frac_to_dec(ratio, 6)})")
    print("C5_PASS: Exact integer Ky Fan 2^r-norm blowup verified for r=1..8 against (27/25)^(r/3)")


# ---------------------------------------------------------------------------
# Certificate C6: Exact rational positive-side verification (all integer m=1..5)
# ---------------------------------------------------------------------------

def verify_C6() -> None:
    # Deterministic suite of rational matrices (signed, sparse, asymmetric) for n=2,3,4
    pairs = [
        (
            [[Fraction(1), Fraction(-2)], [Fraction(3), Fraction(1)]],
            [[Fraction(2), Fraction(1)], [Fraction(-1), Fraction(4)]],
        ),
        (
            [[Fraction(0), Fraction(1), Fraction(-1)], [Fraction(2), Fraction(-1), Fraction(1)], [Fraction(-1), Fraction(3), Fraction(0)]],
            [[Fraction(1), Fraction(2), Fraction(1)], [Fraction(-1), Fraction(1), Fraction(2)], [Fraction(2), Fraction(0), Fraction(-1)]],
        ),
        (
            [
                [Fraction(1), Fraction(-1), Fraction(0), Fraction(2)],
                [Fraction(0), Fraction(2), Fraction(-1), Fraction(1)],
                [Fraction(1), Fraction(0), Fraction(1), Fraction(-2)],
                [Fraction(-1), Fraction(1), Fraction(2), Fraction(0)],
            ],
            [
                [Fraction(2), Fraction(1), Fraction(1), Fraction(0)],
                [Fraction(1), Fraction(-1), Fraction(2), Fraction(1)],
                [Fraction(0), Fraction(2), Fraction(1), Fraction(1)],
                [Fraction(1), Fraction(0), Fraction(-1), Fraction(3)],
            ],
        ),
    ]
    for idx, (A, B) in enumerate(pairs):
        n = len(A)
        C = mat_had(A, B)
        Cabs = mat_abs(C)
        M1 = mat_mul(C, mat_T(C))
        M1t = mat_mul(Cabs, mat_T(Cabs))
        U = mat_had(A, A)
        V = mat_had(B, B)
        M2 = mat_mul(U, mat_T(V))
        M2T = mat_T(M2)

        # Check (M2 + M2^T)/2 >= M1t entrywise
        for i in range(n):
            for j in range(n):
                assert M2[i][j] + M2T[i][j] >= 2 * M1t[i][j]

        # Check exact trace equality Tr(M1) = Tr(M1t) = Tr(M2)
        assert mat_trace(M1) == mat_trace(M1t) == mat_trace(M2)

        # Check for m = 1..5: Tr(M1^m) <= Tr(M1t^m) <= Tr(M1t^{m-1} M2)
        # and for even m = 2, 4: Tr(M1^m) <= Tr((M2 M2^T)^(m/2))
        G2 = mat_mul(M2, M2T)
        for m in range(1, 6):
            t1 = mat_trace(mat_pow(M1, m))
            t1t = mat_trace(mat_pow(M1t, m))
            t_cross = mat_trace(mat_mul(mat_pow(M1t, m - 1), M2))
            assert t1 <= t1t <= t_cross
            if m % 2 == 0:
                t2 = mat_trace(mat_pow(G2, m // 2))
                assert t1 <= t1t <= t2
    print("C6_PASS: Positive-side exact-Q inequalities verified on deterministic rational suite (n=2..4, m=1..5)")




# ---------------------------------------------------------------------------
# Certificate C7: Exact integer 4-vector moment counterexample (Remark 4.4)
#   a = (458, 336, 109, 97), b = (470, 255, 252, 23)
#   Exact sum(a) = sum(b) = 1000, sum(a^m) < sum(b^m) for ALL integers m >= 2
#   (verified directly for 2 <= m <= 54, and 470^54 > 4 * 458^54 proves all m >= 54),
#   while sum(a^(7/2)) > sum(b^(7/2)) certified via exact rational sqrt bounds.
# ---------------------------------------------------------------------------

def verify_C7() -> None:
    a = [458, 336, 109, 97]
    b = [470, 255, 252, 23]
    assert sum(a) == 1000 and sum(b) == 1000
    assert a[0] > a[1] > a[2] > a[3] > 0 and b[0] > b[1] > b[2] > b[3] > 0
    assert b[0] > a[0]
    # Exact check for 2 <= m <= 54
    for m in range(2, 55):
        sa = sum(x ** m for x in a)
        sb = sum(x ** m for x in b)
        assert sa < sb, f"m={m}: {sa} >= {sb}"
    # Tail certificate for ALL m >= 54: 470^54 > 4 * 458^54 => b1^m > 4 a1^m >= sum(a_i^m)
    assert (b[0] ** 54) > 4 * (a[0] ** 54)
    # Exact rational certification of sum(a_i^(7/2)) > sum(b_i^(7/2)) using sqrt bounds
    s_a_lo = Fraction(0)
    for x in a:
        r_lo, _ = rational_kth_root_bounds(Fraction(x), 2, 20)
        s_a_lo += Fraction(x ** 3) * r_lo
    s_b_hi = Fraction(0)
    for x in b:
        _, r_hi = rational_kth_root_bounds(Fraction(x), 2, 20)
        s_b_hi += Fraction(x ** 3) * r_hi
    gap = s_a_lo - s_b_hi
    assert gap > 0
    print(f"C7_PASS: Exact 4-vector a={a}, b={b}: sum=1000, all m>=2 strict (tail M0=54), p=7/2 gap > {frac_to_dec(gap, 4)}")


# ---------------------------------------------------------------------------
# Certificate C8: Signed (2m+2)-cycle equality hierarchy E_{m+1}(n) < E_m(n)
# ---------------------------------------------------------------------------

def verify_C8() -> None:
    for m in (2, 3, 4):
        n = m + 1
        A = [[Fraction(0) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            A[i][i] = Fraction(1)
            if i < n - 1:
                A[i][i + 1] = Fraction(1)
            else:
                A[i][0] = Fraction(-1)
        B = mat_abs(A)
        C = mat_had(A, B)
        M1 = mat_mul(C, mat_T(C))
        M2 = mat_mul(mat_had(A, A), mat_T(mat_had(B, B)))
        # Equality for all k <= m, strict inequality at k = m + 1
        for k in range(1, m + 1):
            assert mat_trace(mat_pow(M1, k)) == mat_trace(mat_pow(M2, k))
        t1 = mat_trace(mat_pow(M1, m + 1))
        t2 = mat_trace(mat_pow(M2, m + 1))
        assert t1 < t2
    print("C8_PASS: Signed (2m+2)-cycle hierarchy E_{m+1}(m+1) < E_m(m+1) verified for m=2,3,4")


def main() -> int:
    verify_C1()
    verify_C2()
    verify_C3()
    verify_C4()
    verify_C5()
    verify_C6()
    verify_C7()
    verify_C8()
    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
