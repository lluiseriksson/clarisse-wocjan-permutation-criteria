"""Zero-float exact rational verifier for the Clarisse-Wocjan (2006) Conjecture.

Checks with pure exact rational arithmetic (fractions.Fraction, zero floats):
  1. AST zero-float self-check (0 float literals, 0 float calls, 0 float imports).
  2. Exact Z2 x Z2 orbit enumeration and Burnside count N(r) for r = 2..6, plus
     direct bijection with S_{2r}/T cosets modulo tau for r = 2..4.
  3. Exact algebraic/spectral & rational primal/dual certificates for all 6
     universal building blocks (rho_c, rho_PT^(2), rho_2Bell, omega_4,
     rho_W(1/2), and locally filtered 3-qubit Shifts UPB state rho_Shifts^filt).
  4. Exhaustive verification of all ordered pairs (C1, C2) for:
       - Theorem 2 (d >= 3, r = 2..6: 68,074 ordered pairs)
       - Theorem 3 (d = 2 qubits, r = 3..6: 68,072 ordered pairs).
"""

import ast
import os
import sys
from fractions import Fraction
from itertools import combinations, permutations, product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certs_data import DUAL_Y_CERTS, PRIMAL_HTF_DENOM, PRIMAL_HTF_W


# ---------------------------------------------------------------------------
# 1. Exact AST Zero-Float Audit
# ---------------------------------------------------------------------------

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}


def audit_zero_float(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=filepath)
    float_literals = 0
    float_calls = 0
    bad_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                bad_imports += 1
    return (float_literals, float_calls, bad_imports)


# ---------------------------------------------------------------------------
# 2. Exact Rational Linear Algebra Primitives
# ---------------------------------------------------------------------------

def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_mul(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def mat_eq(A, B):
    if len(A) != len(B) or len(A[0]) != len(B[0]):
        return False
    return all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A[0])))


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def mat_eye(n):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_scale(c, A):
    return [[c * x for x in row] for row in A]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def ldlt_pd_exact(M):
    """Exact rational LDL^T check: returns (True, D) iff symmetric M is strictly PD."""
    n = len(M)
    for i in range(n):
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                return False, []
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for i in range(n):
        L[i][i] = Fraction(1)
        for j in range(i):
            s = M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            L[i][j] = s / D[j]
        D[i] = M[i][i] - sum(L[i][k] * L[i][k] * D[k] for k in range(i))
        if D[i] <= 0:
            return False, D
    return True, D


def inv_exact(M):
    """Exact rational Gauss-Jordan matrix inverse."""
    n = len(M)
    A = [row[:] + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Singular matrix in inv_exact"
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def charpoly_faddeev(A):
    """Exact characteristic polynomial det(xI - A) via Faddeev-LeVerrier.

    Returns list [c_0, c_1, ..., c_n] where det(xI - A) = sum_k c_k x^k, c_n = 1.
    """
    n = len(A)
    c = [Fraction(0)] * (n + 1)
    c[n] = Fraction(1)
    M = [[Fraction(0)] * n for _ in range(n)]
    I = mat_eye(n)
    for k in range(1, n + 1):
        if k == 1:
            M = [row[:] for row in A]
        else:
            M = mat_mul(A, mat_add(M, mat_scale(c[n - k + 1], I)))
        c[n - k] = -mat_trace(M) / k
    return c


def poly_mul(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_pow(p, e):
    res = [Fraction(1)]
    for _ in range(e):
        res = poly_mul(res, p)
    return res


def is_psd_symmetric_descartes(A):
    """For a real symmetric matrix A, all eigenvalues are real.

    By Descartes' rule of signs, all eigenvalues are >= 0 iff the characteristic
    polynomial det(xI - A) = sum_k c_k x^k has (-1)^(n-k) c_k >= 0 for all k.
    """
    n = len(A)
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    c = charpoly_faddeev(A)
    for k in range(n + 1):
        sign = 1 if (n - k) % 2 == 0 else -1
        if sign * c[k] < 0:
            return False
    return True


def binom(n, k):
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= (n - k + i)
        den *= i
    return num // den


# ---------------------------------------------------------------------------
# 3. Theorem 1: Z2 x Z2 Orbit Classification & Exact Burnside Count
# ---------------------------------------------------------------------------

def cw_classes(r):
    """Enumerate all non-trivial Clarisse-Wocjan Theorem 3 classes on [r]."""
    all_v = frozenset(range(r))
    seen = set()
    classes = []
    for m in range(r // 2 + 1):
        for H_tup in combinations(range(r), m):
            H = frozenset(H_tup)
            rem = sorted(all_v - H)
            for T_tup in combinations(rem, m):
                T = frozenset(T_tup)
                S = sorted(all_v - H - T)
                for k in range(len(S) + 1):
                    for F_tup in combinations(S, k):
                        F = frozenset(F_tup)
                        L = frozenset(S) - F
                        key = (frozenset([F, L]), frozenset([H, T]))
                        if key not in seen:
                            seen.add(key)
                            if not (m == 0 and (len(F) == 0 or len(L) == 0)):
                                classes.append((F, L, H, T))
    return classes


def burnside_formula(r):
    even_term = binom(r, r // 2) if r % 2 == 0 else 0
    total = binom(2 * r, r) + (1 << r) + even_term
    assert total % 4 == 0
    return total // 4 - 1


def verify_theorem1_bijection():
    print("[1/5] Verifying Theorem 1: direct S_{2r} permutation-coset bijection & Burnside count N(r)...")

    def fact(n):
        res = 1
        for k in range(2, n + 1):
            res *= k
        return res

    # Explicit entry-index verification for all sigma in S_{2r} (r = 2, 3, 4):
    # Using 0-indexed slots 0..2r-1 (so odd 1-based positions are even 0-based indices):
    # [Lambda_sigma(rho)]_{k_0, ..., k_{2r-1}} = rho_{k_{sigma(0)}, ..., k_{sigma(2r-1)}}.
    # Input slot j holds output coordinate k_{sigma(j)}, which is a row index iff sigma(j) % 2 == 0,
    # i.e. R_sigma = {j : sigma(j) is a row position} = sigma^{-1}(O).
    for r in range(2, 5):
        all_idx = frozenset(range(2 * r))
        coset_counts = {}
        perm_orbits = set()
        for sig in permutations(range(2 * r)):
            R_sig = frozenset(j for j in range(2 * r) if sig[j] % 2 == 0)
            C_sig = all_idx - R_sig
            coset_key = frozenset([R_sig, C_sig])
            coset_counts[coset_key] = coset_counts.get(coset_key, 0) + 1

            # Left multiplication by tau (left-to-right composition: (tau * sig)(j) = sig(tau(j)))
            R_tau_sig = frozenset(j for j in range(2 * r) if sig[j ^ 1] % 2 == 0)
            assert R_tau_sig == frozenset(x ^ 1 for x in R_sig), "R_{tau*sigma} != tau(R_sigma)"
            C_tau_sig = all_idx - R_tau_sig
            orbit = frozenset([coset_key, frozenset([R_tau_sig, C_tau_sig])])
            perm_orbits.add(orbit)

            # Verify role map (F, L, H, T) on r=2 example sigma = (1 2 3) -> 0-based (1, 2, 0, 3)
            if r == 2 and sig == (1, 2, 0, 3):
                assert R_sig == frozenset([1, 2])  # 1-based {2, 3} -> roles (L, F), partial transpose

        expected_cosets = binom(2 * r, r) // 2
        expected_coset_size = 2 * fact(r) * fact(r)
        assert len(coset_counts) == expected_cosets
        assert all(cnt == expected_coset_size for cnt in coset_counts.values())

        mapped = set()
        for m in range(r // 2 + 1):
            for H_tup in combinations(range(r), m):
                H = frozenset(H_tup)
                rem = sorted(frozenset(range(r)) - H)
                for T_tup in combinations(rem, m):
                    T = frozenset(T_tup)
                    S = sorted(frozenset(range(r)) - H - T)
                    for k in range(len(S) + 1):
                        for F_tup in combinations(S, k):
                            F = frozenset(F_tup)
                            L = frozenset(S) - F
                            R_set = frozenset(
                                [2 * p for p in F]
                                + [2 * p + 1 for p in L]
                                + [2 * p for p in H]
                                + [2 * p + 1 for p in H]
                            )
                            C_set = all_idx - R_set
                            R_tau = frozenset(x ^ 1 for x in R_set)
                            C_tau = all_idx - R_tau
                            orbit = frozenset([
                                frozenset([R_set, C_set]),
                                frozenset([R_tau, C_tau]),
                            ])
                            mapped.add(orbit)
        assert mapped == perm_orbits, f"Bijection mismatch at r={r}"
        assert len(perm_orbits) - 1 == burnside_formula(r)
        print(
            f"  r={r}: enumerated all {fact(2*r)} perms in S_{2*r}; {expected_cosets} cosets of size "
            f"{expected_coset_size}; exact bijection with Omega_{r}/V_4 ({len(perm_orbits)-1} non-trivial classes) PASS"
        )

    for r in range(2, 7):
        cls = cw_classes(r)
        expected = burnside_formula(r)
        assert len(cls) == expected, (r, len(cls), expected)
        print(f"  r={r}: N(r) = {len(cls)} (Burnside formula = {expected}) PASS")


# ---------------------------------------------------------------------------
# 4. Exact-Q Verification of All 6 Universal Building Blocks
# ---------------------------------------------------------------------------

def verify_block1_rho_c():
    print("[2/5] Verifying Block 1 (3x3 chessboard PPT bound entangled state rho_c)...")
    raw = [
        [1, 0, 1, 0, 0, 0, 1, 0, 0],
        [0, 1, 0, 0, 0, -1, 0, -1, 0],
        [1, 0, 2, 0, -1, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, -1, 0, 1, 0],
        [0, 0, -1, 0, 1, 0, 1, 0, 0],
        [0, -1, 0, -1, 0, 2, 0, 0, 0],
        [1, 0, 0, 0, 1, 0, 2, 0, 0],
        [0, -1, 0, 1, 0, 0, 0, 2, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0],
    ]
    rho_c = [[Fraction(x, 12) for x in row] for row in raw]
    assert mat_eq(rho_c, mat_T(rho_c))
    assert mat_trace(rho_c) == 1
    P4 = mat_scale(Fraction(4), rho_c)
    assert mat_eq(mat_mul(P4, P4), P4), "4*rho_c must be idempotent"
    assert mat_trace(mat_mul(rho_c, rho_c)) == Fraction(1, 4)

    rho_pt = [[Fraction(0)] * 9 for _ in range(9)]
    R_c = [[Fraction(0)] * 9 for _ in range(9)]
    for i in range(3):
        for j in range(3):
            for k in range(3):
                for l in range(3):
                    val = rho_c[3 * i + j][3 * k + l]
                    rho_pt[3 * i + l][3 * k + j] = val
                    R_c[3 * i + k][3 * j + l] = val
    P4_pt = mat_scale(Fraction(4), rho_pt)
    assert mat_eq(rho_pt, mat_T(rho_pt))
    assert mat_eq(mat_mul(P4_pt, P4_pt), P4_pt), "4*rho_c^{T_B} must be idempotent (exact PPT)"

    RtR = mat_mul(mat_T(R_c), R_c)
    cp = charpoly_faddeev(RtR)
    expected_cp = poly_mul(
        poly_mul([Fraction(0), Fraction(0), Fraction(0), Fraction(1)], [Fraction(-1, 9), Fraction(1)]),
        poly_pow([Fraction(-1, 36), Fraction(1)], 5),
    )
    assert cp == expected_cp, f"Unexpected charpoly for R_c^T R_c: {cp}"
    assert Fraction(1, 3) + 5 * Fraction(1, 6) == Fraction(7, 6) > 1

    rc2 = mat_mul(rho_c, rho_c)
    trA = [[sum(rc2[3 * i + j][3 * i + k] for i in range(3)) for k in range(3)] for j in range(3)]
    trB = [[sum(rc2[3 * i + j][3 * k + j] for j in range(3)) for k in range(3)] for i in range(3)]
    expected_tr = mat_scale(Fraction(1, 12), mat_eye(3))
    assert mat_eq(trA, expected_tr) and mat_eq(trB, expected_tr)
    assert Fraction(3, 4) < 1
    print("  Block 1 (rho_c): PSD/PPT projectors, ||R||_1 = 7/6 > 1, ||HF||_1 = sqrt(3)/2 < 1, ||HH||_1 = 1/2 < 1 PASS")


def verify_block2_rho_pt2():
    print("  Verifying Block 2 (2x2 exact X-state rho_PT^(2))...")
    rho = [
        [Fraction(2, 8), Fraction(0), Fraction(0), Fraction(1, 8)],
        [Fraction(0), Fraction(4, 8), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1, 8), Fraction(0), Fraction(0), Fraction(2, 8)],
    ]
    assert mat_eq(rho, mat_T(rho)) and mat_trace(rho) == 1
    cp_rho = charpoly_faddeev(rho)
    exp_rho = poly_mul(
        poly_mul([Fraction(0), Fraction(1)], [Fraction(-1, 8), Fraction(1)]),
        poly_mul([Fraction(-3, 8), Fraction(1)], [Fraction(-1, 2), Fraction(1)]),
    )
    assert cp_rho == exp_rho
    assert mat_trace(mat_mul(rho, rho)) == Fraction(13, 32) < 1

    rho_pt = [[Fraction(0)] * 4 for _ in range(4)]
    R_mat = [[Fraction(0)] * 4 for _ in range(4)]
    for i in range(2):
        for j in range(2):
            for k in range(2):
                for l in range(2):
                    v = rho[2 * i + j][2 * k + l]
                    rho_pt[2 * i + l][2 * k + j] = v
                    R_mat[2 * i + k][2 * j + l] = v
    cp_pt = charpoly_faddeev(rho_pt)
    exp_pt = poly_mul(
        poly_pow([Fraction(-1, 4), Fraction(1)], 2),
        [Fraction(-1, 64), Fraction(-1, 2), Fraction(1)],
    )
    assert cp_pt == exp_pt
    assert 5 > 4

    RtR = mat_mul(mat_T(R_mat), R_mat)
    cp_R = charpoly_faddeev(RtR)
    exp_R = poly_mul(
        poly_pow([Fraction(-1, 64), Fraction(1)], 2),
        [Fraction(1, 256), Fraction(-3, 8), Fraction(1)],
    )
    assert cp_R == exp_R
    assert 8 < 9

    r2 = mat_mul(rho, rho)
    trA = [[sum(r2[2 * i + j][2 * i + k] for i in range(2)) for k in range(2)] for j in range(2)]
    trB = [[sum(r2[2 * i + j][2 * k + j] for j in range(2)) for k in range(2)] for i in range(2)]
    assert mat_eq(trA, [[Fraction(5, 64), Fraction(0)], [Fraction(0), Fraction(21, 64)]])
    assert mat_eq(trB, [[Fraction(21, 64), Fraction(0)], [Fraction(0), Fraction(5, 64)]])
    assert 105 < 361
    print("  Block 2 (rho_PT^(2)): ||PT||_1 = (2+sqrt(5))/4 > 1, ||R||_1 = (1+2*sqrt(2))/4 < 1, ||HF||_1 = (sqrt(5)+sqrt(21))/8 < 1 PASS")


def verify_block3_2bell():
    print("  Verifying Block 3 (4-qubit pure double-Bell state rho_2Bell)...")
    v = [Fraction(0)] * 16
    for a in (0, 1):
        for b in (0, 1):
            v[8 * a + 4 * b + 2 * a + b] = Fraction(1, 2)
    rho = [[v[i] * v[j] for j in range(16)] for i in range(16)]
    assert mat_trace(rho) == 1 and mat_eq(mat_mul(rho, rho), rho)

    def perm4(cfg):
        rows_ax, cols_ax = [], []
        for p, ch in enumerate(cfg):
            if ch == "F":
                rows_ax.append(p)
                cols_ax.append(p + 4)
            elif ch == "L":
                rows_ax.append(p + 4)
                cols_ax.append(p)
            elif ch == "H":
                rows_ax.extend([p, p + 4])
            elif ch == "T":
                cols_ax.extend([p, p + 4])
        M = [[Fraction(0)] * 16 for _ in range(16)]
        for bits in product((0, 1), repeat=8):
            ri = 8 * bits[0] + 4 * bits[1] + 2 * bits[2] + bits[3]
            ci = 8 * bits[4] + 4 * bits[5] + 2 * bits[6] + bits[7]
            val = rho[ri][ci]
            if val == 0:
                continue
            r_idx = 0
            for ax in rows_ax:
                r_idx = 2 * r_idx + bits[ax]
            c_idx = 0
            for ax in cols_ax:
                c_idx = 2 * c_idx + bits[ax]
            M[r_idx][c_idx] = val
        return M

    M1 = perm4(("H", "T", "F", "F"))
    G1 = mat_mul(mat_T(M1), M1)
    assert mat_eq(mat_mul(mat_scale(Fraction(4), G1), mat_scale(Fraction(4), G1)), mat_scale(Fraction(4), G1))
    assert mat_trace(G1) == Fraction(1)

    M1p = perm4(("H", "T", "F", "L"))
    G1p = mat_mul(mat_T(M1p), M1p)
    assert mat_eq(mat_mul(mat_scale(Fraction(4), G1p), mat_scale(Fraction(4), G1p)), mat_scale(Fraction(4), G1p))
    assert mat_trace(G1p) == Fraction(1)

    M2 = perm4(("H", "T", "H", "T"))
    G2 = mat_mul(mat_T(M2), M2)
    assert mat_eq(mat_mul(G2, G2), G2) and mat_trace(G2) == Fraction(1)
    print("  Block 3 (rho_2Bell): ||R_ab x id||_1 = ||R_ab x T_e||_1 = 2 > 1, ||R_(ac),(be)||_1 = 1 PASS")


def verify_block4_omega4():
    print("  Verifying Block 4 (4-qubit block-orthogonal state omega_4)...")
    u0 = [Fraction(0)] * 16
    u0[0] = Fraction(1)
    u0[12] = Fraction(1)
    u1 = [Fraction(0)] * 16
    u1[1] = Fraction(1)
    u1[14] = Fraction(1)
    rho1 = [[Fraction(u0[i] * u0[j] + u1[i] * u1[j], 4) for j in range(16)] for i in range(16)]
    sig_sep = [[Fraction(0)] * 16 for _ in range(16)]
    for ab in range(4):
        sig_sep[4 * ab + 3][4 * ab + 3] = Fraction(1, 4)
    omega = mat_add(mat_scale(Fraction(2, 5), rho1), mat_scale(Fraction(3, 5), sig_sep))
    assert mat_eq(omega, mat_T(omega)) and mat_trace(omega) == 1
    cp_om = charpoly_faddeev(omega)
    exp_om = poly_mul(
        poly_mul([Fraction(0)] * 10 + [Fraction(1)], poly_pow([Fraction(-1, 5), Fraction(1)], 2)),
        poly_pow([Fraction(-3, 20), Fraction(1)], 4),
    )
    assert cp_om == exp_om

    M1 = [[Fraction(0)] * 16 for _ in range(16)]
    M2 = [[Fraction(0)] * 16 for _ in range(16)]
    for bits in product((0, 1), repeat=8):
        a, b, c, e, ap, bp, cp_b, ep = bits
        val = omega[8 * a + 4 * b + 2 * c + e][8 * ap + 4 * bp + 2 * cp_b + ep]
        if val == 0:
            continue
        M1[8 * a + 4 * ap + 2 * c + e][8 * b + 4 * bp + 2 * cp_b + ep] = val
        M2[8 * a + 4 * ap + 2 * c + ep][8 * b + 4 * bp + 2 * cp_b + e] = val

    cp_M1 = charpoly_faddeev(mat_mul(mat_T(M1), M1))
    exp_M1 = poly_mul(
        poly_mul([Fraction(0)] * 7 + [Fraction(1)], [Fraction(-9, 100), Fraction(1)]),
        poly_pow([Fraction(-1, 100), Fraction(1)], 8),
    )
    assert cp_M1 == exp_M1
    assert Fraction(3, 10) + 8 * Fraction(1, 10) == Fraction(11, 10) > 1

    cp_M2 = charpoly_faddeev(mat_mul(mat_T(M2), M2))
    exp_M2 = poly_mul(
        poly_mul(
            poly_mul([Fraction(0)] * 9 + [Fraction(1)], [Fraction(-9, 100), Fraction(1)]),
            poly_pow([Fraction(-1, 50), Fraction(1)], 2),
        ),
        poly_pow([Fraction(-1, 100), Fraction(1)], 4),
    )
    assert cp_M2 == exp_M2
    assert 8 < 9
    print("  Block 4 (omega_4): ||R_ab x id_ce||_1 = 11/10 > 1, ||R_ab x T_e||_1 = (7+2*sqrt(2))/10 < 1 PASS")


def verify_block5_werner():
    print("  Verifying Block 5 (2-qubit Werner state rho_W(1/2))...")
    rho = [
        [Fraction(3, 8), Fraction(0), Fraction(0), Fraction(2, 8)],
        [Fraction(0), Fraction(1, 8), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1, 8), Fraction(0)],
        [Fraction(2, 8), Fraction(0), Fraction(0), Fraction(3, 8)],
    ]
    assert mat_trace(rho) == 1
    ok_pd, _ = ldlt_pd_exact(rho)
    assert ok_pd
    assert mat_trace(mat_mul(rho, rho)) == Fraction(7, 16)
    R_w = [
        [Fraction(3, 8), Fraction(0), Fraction(0), Fraction(1, 8)],
        [Fraction(0), Fraction(2, 8), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(2, 8), Fraction(0)],
        [Fraction(1, 8), Fraction(0), Fraction(0), Fraction(3, 8)],
    ]
    cp_Rw = charpoly_faddeev(mat_mul(mat_T(R_w), R_w))
    exp_Rw = poly_mul(
        [Fraction(-1, 4), Fraction(1)],
        poly_pow([Fraction(-1, 16), Fraction(1)], 3),
    )
    assert cp_Rw == exp_Rw
    assert Fraction(1, 2) + 3 * Fraction(1, 4) == Fraction(5, 4) > 1
    r2 = mat_mul(rho, rho)
    trA = [[sum(r2[2 * i + j][2 * i + k] for i in range(2)) for k in range(2)] for j in range(2)]
    trB = [[sum(r2[2 * i + j][2 * k + j] for j in range(2)) for k in range(2)] for i in range(2)]
    assert mat_eq(trA, mat_scale(Fraction(7, 32), mat_eye(2)))
    assert mat_eq(trB, mat_scale(Fraction(7, 32), mat_eye(2)))
    assert 14 < 16
    print("  Block 5 (rho_W(1/2)): ||R||_1 = 5/4 > 1, ||HF||_1 = sqrt(14)/4 < 1, ||HH||_1 = sqrt(7)/4 < 1 PASS")


def build_shifts_filtered_q():
    def outer_q(a, b, c):
        v = [x * y * z for x in a for y in b for z in c]
        return [[Fraction(v[i] * v[j]) for j in range(8)] for i in range(8)]

    P0 = outer_q([1, 0], [1, 0], [1, 0])
    P1 = outer_q([1, 1], [0, 1], [1, -1])
    P2 = outer_q([0, 1], [1, -1], [1, 1])
    P3 = outer_q([1, -1], [1, 1], [0, 1])
    A_int = [[Fraction((4 if i == j else 0) - 4 * P0[i][j] - P1[i][j] - P2[i][j] - P3[i][j])
              for j in range(8)] for i in range(8)]
    rho_shifts = mat_scale(Fraction(1, 16), A_int)
    f_vec = [a * b * c for a in (2, 5) for b in (2, 1) for c in (2, 3)]
    B_int = [[A_int[i][j] * f_vec[i] * f_vec[j] for j in range(8)] for i in range(8)]
    tr_B = mat_trace(B_int)
    assert tr_B == 3977
    rho_sh = mat_scale(Fraction(1, tr_B), B_int)
    return rho_shifts, rho_sh


def perm3_q(rho, cfg):
    rows_ax, cols_ax = [], []
    for p, ch in enumerate(cfg):
        if ch == "F":
            rows_ax.append(p)
            cols_ax.append(p + 3)
        elif ch == "L":
            rows_ax.append(p + 3)
            cols_ax.append(p)
        elif ch == "H":
            rows_ax.extend([p, p + 3])
        elif ch == "T":
            cols_ax.extend([p, p + 3])
    nr = 1 << len(rows_ax)
    nc = 1 << len(cols_ax)
    M = [[Fraction(0)] * nc for _ in range(nr)]
    for bits in product((0, 1), repeat=6):
        ri = 4 * bits[0] + 2 * bits[1] + bits[2]
        ci = 4 * bits[3] + 2 * bits[4] + bits[5]
        val = rho[ri][ci]
        if val == 0:
            continue
        r_idx = 0
        for ax in rows_ax:
            r_idx = 2 * r_idx + bits[ax]
        c_idx = 0
        for ax in cols_ax:
            c_idx = 2 * c_idx + bits[ax]
        M[r_idx][c_idx] = val
    return M


def verify_block6_shifts_filtered():
    print("[3/5] Verifying Block 6 (locally filtered 3-qubit Shifts UPB state, ALL 64 configs exact-Q)...")
    rho_shifts, rho_sh = build_shifts_filtered_q()
    assert mat_trace(rho_shifts) == 1
    P_sh = mat_scale(Fraction(4), rho_shifts)
    assert mat_eq(mat_mul(P_sh, P_sh), P_sh)
    for pt_cfg in [("L", "F", "F"), ("F", "L", "F"), ("F", "F", "L")]:
        assert is_psd_symmetric_descartes(perm3_q(rho_shifts, pt_cfg))

    # Also verify unfiltered Shifts UPB realignment charpoly across all 3 single-realignment orbits:
    # det(x I - (16 M)^T (16 M)) = x^2 (x^3 - 32 x^2 + 196 x - 256)^2, proving norm > 1 on all 3 cuts!
    cubic = [Fraction(-256), Fraction(196), Fraction(-32), Fraction(1)]
    exp_unfilt_cp = poly_mul([Fraction(0), Fraction(0), Fraction(1)], poly_mul(cubic, cubic))
    for unfilt_cfg in [("H", "T", "F"), ("F", "H", "T"), ("H", "F", "T")]:
        M_u = mat_scale(Fraction(16), perm3_q(rho_shifts, unfilt_cfg))
        cp_u = charpoly_faddeev(mat_mul(mat_T(M_u), M_u))
        assert cp_u == exp_unfilt_cp, f"Unexpected unfiltered Shifts charpoly on {unfilt_cfg}"
    print("  Unfiltered Shifts UPB: all 3 single-realignment orbits share x^2(x^3-32x^2+196x-256)^2 (norm > 1) PASS")

    assert mat_trace(rho_sh) == 1
    assert is_psd_symmetric_descartes(rho_sh)
    for pt_cfg in [("L", "F", "F"), ("F", "L", "F"), ("F", "F", "L")]:
        assert is_psd_symmetric_descartes(perm3_q(rho_sh, pt_cfg))

    purity = mat_trace(mat_mul(rho_sh, rho_sh))
    assert purity == Fraction(159577, 385769)
    assert 2 * purity < 1

    M_htf = perm3_q(rho_sh, ("H", "T", "F"))
    W_q = [[Fraction(x, PRIMAL_HTF_DENOM) for x in row] for row in PRIMAL_HTF_W]
    I_minus_WtW = mat_sub(mat_eye(8), mat_mul(mat_T(W_q), W_q))
    ok_pd, _ = ldlt_pd_exact(I_minus_WtW)
    assert ok_pd, "I - W^T W must be strictly PD"
    primal_lb = sum(W_q[i][j] * M_htf[i][j] for i in range(8) for j in range(8))
    assert primal_lb == Fraction(200391, 198850) > 1
    print(f"  Primal certificate HTF: I - W^T W > 0 (LDL^T), Tr(W^T M_HTF) = {primal_lb} > 1 PASS")

    def canon3(cfg):
        def sw_fl(c):
            return tuple({"F": "L", "L": "F"}.get(x, x) for x in c)

        def sw_ht(c):
            return tuple({"H": "T", "T": "H"}.get(x, x) for x in c)

        return min(cfg, sw_fl(cfg), sw_ht(cfg), sw_fl(sw_ht(cfg)))

    certified_orbits = {}
    for cfg in product("FLHT", repeat=3):
        rep = canon3(cfg)
        if rep in certified_orbits:
            continue
        rep_str = "".join(rep)
        if rep_str == "HTF":
            certified_orbits[rep] = ("GT1", primal_lb)
        elif all(ch in "FL" for ch in rep):
            assert is_psd_symmetric_descartes(perm3_q(rho_sh, rep))
            certified_orbits[rep] = ("EQ1", Fraction(1))
        else:
            Mq = perm3_q(rho_sh, rep)
            if len(Mq) < len(Mq[0]):
                Mq = mat_T(Mq)
            n = len(Mq[0])
            if n <= 2:
                bound_sq = n * purity
                assert bound_sq < 1
                certified_orbits[rep] = ("LT1_CS", bound_sq)
            else:
                assert rep_str in DUAL_Y_CERTS, f"Missing dual cert for {rep_str}"
                den, Y_int = DUAL_Y_CERTS[rep_str]
                Yq = [[Fraction(x, den) for x in row] for row in Y_int]
                ok_y, _ = ldlt_pd_exact(Yq)
                assert ok_y, f"Y not PD for {rep_str}"
                Yinv = inv_exact(Yq)
                MtM = mat_mul(mat_T(Mq), Mq)
                trY = mat_trace(Yq)
                trYM = mat_trace(mat_mul(Yinv, MtM))
                prod_bound = trY * trYM
                assert prod_bound < 1, f"Dual bound failed for {rep_str}: {prod_bound}"
                certified_orbits[rep] = ("LT1_MCS", prod_bound)

    assert len(certified_orbits) == 20
    gt1_cfgs = [cfg for cfg in product("FLHT", repeat=3) if certified_orbits[canon3(cfg)][0] == "GT1"]
    assert set(gt1_cfgs) == {("H", "T", "F"), ("H", "T", "L"), ("T", "H", "F"), ("T", "H", "L")}
    print("  All 20 Z2xZ2 orbits (64/64 configs) of rho_Shifts^filt certified in exact Q! PASS")


# ---------------------------------------------------------------------------
# 5. Exhaustive Ordered-Pair Verification for Theorems 2 & 3 (r = 2..6)
# ---------------------------------------------------------------------------

def role(C, p):
    F, L, H, T = C
    if p in F:
        return "F"
    if p in L:
        return "L"
    if p in H:
        return "H"
    return "T"


def verify_all_ordered_pairs():
    print("[4/5] Verifying Theorem 2 (d >= 3, r = 2..6: 68,074 ordered pairs)...")
    total_t2 = 0
    for r in range(2, 7):
        cls = cw_classes(r)
        counts = {"1a_rho_c": 0, "1b1_rho_PT2": 0, "1b2_2Bell": 0, "2a_rho_PT2": 0, "2b_omega4": 0}
        for i, C1 in enumerate(cls):
            F1, L1, H1, T1 = C1
            for j, C2 in enumerate(cls):
                if i == j:
                    continue
                F2, L2, H2, T2 = C2
                found = None
                for u in H1:
                    for v in T1:
                        if not ((u in H2 and v in T2) or (u in T2 and v in H2)):
                            found = ("1a_rho_c", (u, v))
                            break
                    if found:
                        break
                if not found and len(H1) == 0 and len(H2) > 0:
                    u = next(iter(H2 | T2))
                    v = next(iter(L1 if u in F1 else F1))
                    found = ("1b1_rho_PT2", (u, v))
                if not found and 0 < len(H1) < len(H2):
                    if H1.issubset(H2) and T1.issubset(T2):
                        found = ("1b2_2Bell", (next(iter(H1)), next(iter(T1)), next(iter(H2 - H1)), next(iter(T2 - T1))))
                    elif H1.issubset(T2) and T1.issubset(H2):
                        found = ("1b2_2Bell", (next(iter(H1)), next(iter(T1)), next(iter(T2 - H1)), next(iter(H2 - T1))))
                if not found:
                    assert frozenset([H1, T1]) == frozenset([H2, T2])
                    for u in F1:
                        for v in L1:
                            if not ((u in F2 and v in L2) or (u in L2 and v in F2)):
                                found = ("2a_rho_PT2", (u, v))
                                break
                        if found:
                            break
                if not found:
                    assert (len(F1) == 0 or len(L1) == 0) and len(H1) > 0 and len(F2) > 0 and len(L2) > 0
                    found = ("2b_omega4", (next(iter(H1)), next(iter(T1)), next(iter(F2)), next(iter(L2))))

                kind, ps = found
                counts[kind] += 1
                assert len(set(ps)) == len(ps)
                r1 = tuple(role(C1, p) for p in ps)
                r2 = tuple(role(C2, p) for p in ps)
                if kind == "1a_rho_c":
                    assert set(r1) == {"H", "T"} and set(r2) != {"H", "T"}
                elif kind in ("1b1_rho_PT2", "2a_rho_PT2"):
                    assert set(r1) == {"F", "L"} and set(r2) != {"F", "L"}
                elif kind == "1b2_2Bell":
                    assert r1[:2] in (("H", "T"), ("T", "H")) and r1[2] in "FL" and r1[3] in "FL"
                    assert r2 in (("H", "T", "H", "T"), ("T", "H", "T", "H"))
                elif kind == "2b_omega4":
                    assert r1[:2] in (("H", "T"), ("T", "H")) and r1[2] == r1[3] and r1[2] in "FL"
                    assert r2[:2] in (("H", "T"), ("T", "H")) and set(r2[2:]) == {"F", "L"}
        n_pairs = len(cls) * (len(cls) - 1)
        total_t2 += n_pairs
        print(f"  Theorem 2 r={r}: {n_pairs:5d} ordered pairs verified | {counts}")
    assert total_t2 == 68074

    print("[5/5] Verifying Theorem 3 (d = 2 qubits, r = 3..6: 68,072 ordered pairs)...")
    total_t3 = 0
    for r in range(3, 7):
        cls = cw_classes(r)
        counts = {
            "q_1a1_shifts": 0,
            "q_1a2_werner": 0,
            "q_1a2_rhoc4q": 0,
            "q_1b1_rhoPT2": 0,
            "q_1b2_2Bell": 0,
            "q_2a_rhoPT2": 0,
            "q_2b_omega4": 0,
        }
        all_v = frozenset(range(r))
        for i, C1 in enumerate(cls):
            F1, L1, H1, T1 = C1
            for j, C2 in enumerate(cls):
                if i == j:
                    continue
                F2, L2, H2, T2 = C2
                found = None
                if len(H1) == 1:
                    u = next(iter(H1))
                    v = next(iter(T1))
                    if not ((u in H2 and v in T2) or (u in T2 and v in H2)):
                        w = next(iter(all_v - {u, v}))
                        found = ("q_1a1_shifts", (u, v, w))
                if not found and len(H1) >= 2:
                    for u in H1:
                        for v in T1:
                            if not ((u in H2 and v in T2) or (u in T2 and v in H2)):
                                if not ((u in F2 and v in L2) or (u in L2 and v in F2)):
                                    found = ("q_1a2_werner", (u, v))
                                    break
                        if found:
                            break
                    if not found and ((H1.issubset(F2) and T1.issubset(L2)) or (H1.issubset(L2) and T1.issubset(F2))):
                        hl = sorted(H1)
                        tl = sorted(T1)
                        found = ("q_1a2_rhoc4q", (hl[0], hl[1], tl[0], tl[1]))
                if not found and len(H1) == 0 and len(H2) > 0:
                    u = next(iter(H2 | T2))
                    v = next(iter(L1 if u in F1 else F1))
                    found = ("q_1b1_rhoPT2", (u, v))
                if not found and 0 < len(H1) < len(H2):
                    if H1.issubset(H2) and T1.issubset(T2):
                        found = ("q_1b2_2Bell", (next(iter(H1)), next(iter(T1)), next(iter(H2 - H1)), next(iter(T2 - T1))))
                    elif H1.issubset(T2) and T1.issubset(H2):
                        found = ("q_1b2_2Bell", (next(iter(H1)), next(iter(T1)), next(iter(T2 - H1)), next(iter(H2 - T1))))
                if not found:
                    assert frozenset([H1, T1]) == frozenset([H2, T2])
                    for u in F1:
                        for v in L1:
                            if not ((u in F2 and v in L2) or (u in L2 and v in F2)):
                                found = ("q_2a_rhoPT2", (u, v))
                                break
                        if found:
                            break
                if not found:
                    assert (len(F1) == 0 or len(L1) == 0) and len(H1) > 0 and len(F2) > 0 and len(L2) > 0
                    found = ("q_2b_omega4", (next(iter(H1)), next(iter(T1)), next(iter(F2)), next(iter(L2))))

                kind, ps = found
                counts[kind] += 1
                assert len(set(ps)) == len(ps)
                r1 = tuple(role(C1, p) for p in ps)
                r2 = tuple(role(C2, p) for p in ps)
                if kind == "q_1a1_shifts":
                    assert r1 in (("H", "T", "F"), ("H", "T", "L"), ("T", "H", "F"), ("T", "H", "L"))
                    assert r2 not in (("H", "T", "F"), ("H", "T", "L"), ("T", "H", "F"), ("T", "H", "L"))
                elif kind == "q_1a2_werner":
                    assert set(r1) == {"H", "T"} and set(r2) != {"H", "T"} and set(r2) != {"F", "L"}
                elif kind == "q_1a2_rhoc4q":
                    assert r1 in (("H", "H", "T", "T"), ("T", "T", "H", "H"))
                    assert r2 in (("F", "F", "L", "L"), ("L", "L", "F", "F"))
                elif kind in ("q_1b1_rhoPT2", "q_2a_rhoPT2"):
                    assert set(r1) == {"F", "L"} and set(r2) != {"F", "L"}
                elif kind == "q_1b2_2Bell":
                    assert r1[:2] in (("H", "T"), ("T", "H")) and r1[2] in "FL" and r1[3] in "FL"
                    assert r2 in (("H", "T", "H", "T"), ("T", "H", "T", "H"))
                elif kind == "q_2b_omega4":
                    assert r1[:2] in (("H", "T"), ("T", "H")) and r1[2] == r1[3] and r1[2] in "FL"
                    assert r2[:2] in (("H", "T"), ("T", "H")) and set(r2[2:]) == {"F", "L"}
        n_pairs = len(cls) * (len(cls) - 1)
        total_t3 += n_pairs
        print(f"  Theorem 3 (qubits) r={r}: {n_pairs:5d} ordered pairs verified | {counts}")
    assert total_t3 == 68072


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    for fn in ["verify_zero_float.py", "certs_data.py"]:
        res = audit_zero_float(os.path.join(here, fn))
        assert res == (0, 0, 0), f"AST zero-float audit failed on {fn}: {res}"
        print(f"AST zero-float audit {fn}: {res} PASS")

    verify_theorem1_bijection()
    verify_block1_rho_c()
    verify_block2_rho_pt2()
    verify_block3_2bell()
    verify_block4_omega4()
    verify_block5_werner()
    verify_block6_shifts_filtered()
    verify_all_ordered_pairs()
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
