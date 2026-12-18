"""Layer 2: 50-digit mpmath high-precision independent verification.

Independently computes singular values / eigenvalues to 50 decimal digits via
mpmath.eigsy on M^T M (never reusing verify_zero_float.py formulas) for all 6
universal building blocks, all 64 three-party configurations of rho_Shifts^filt,
and all 4-qubit / 3-qutrit separation inequalities.
"""

from itertools import product
import mpmath as mp

mp.mp.dps = 110


def trace_norm_mp(M):
    """50+-digit trace norm ||M||_1 = sum_i sqrt(lambda_i(M^T M)) computed at 110 dps."""
    m, n = M.rows, M.cols
    if m >= n:
        G = M.T * M
    else:
        G = M * M.T
    G = (G + G.T) / 2
    vals, _ = mp.eigsy(G)
    total = mp.mpf(0)
    for v in vals:
        if v < -mp.mpf("1e-95"):
            raise AssertionError(f"Negative Gram eigenvalue {v}")
        total += mp.sqrt(max(v, mp.mpf(0)))
    return total


def perm_mat_mp(rho, d, r, cfg):
    rows_ax, cols_ax = [], []
    for p, ch in enumerate(cfg):
        if ch == "F":
            rows_ax.append(p)
            cols_ax.append(p + r)
        elif ch == "L":
            rows_ax.append(p + r)
            cols_ax.append(p)
        elif ch == "H":
            rows_ax.extend([p, p + r])
        elif ch == "T":
            cols_ax.extend([p, p + r])
    nr = d ** len(rows_ax)
    nc = d ** len(cols_ax)
    M = mp.zeros(nr, nc)
    for bits in product(range(d), repeat=2 * r):
        ri = 0
        for p in range(r):
            ri = d * ri + bits[p]
        ci = 0
        for p in range(r):
            ci = d * ci + bits[r + p]
        val = rho[ri, ci]
        if val == 0:
            continue
        r_idx = 0
        for ax in rows_ax:
            r_idx = d * r_idx + bits[ax]
        c_idx = 0
        for ax in cols_ax:
            c_idx = d * c_idx + bits[ax]
        M[r_idx, c_idx] = val
    return M


_MAX_CLOSED_ERR = mp.mpf(0)


def check_close(name, val, exact_val, tol="1e-50"):
    global _MAX_CLOSED_ERR
    diff = abs(val - exact_val)
    assert diff < mp.mpf(tol), f"{name}: |{val} - {exact_val}| = {diff}"
    if diff > _MAX_CLOSED_ERR:
        _MAX_CLOSED_ERR = diff
    print(f"  {name:34s} = {mp.nstr(val, 15)} (err={mp.nstr(diff, 3)}) PASS")
    return diff


def main():
    global _MAX_CLOSED_ERR
    _MAX_CLOSED_ERR = mp.mpf(0)
    print("=== 50+-digit mpmath verification (working mp.dps = 110, tol = 1e-50) ===")

    # Block 1: rho_c (3x3)
    raw_c = [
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
    rho_c = mp.matrix(raw_c) / 12
    print("[Block 1: rho_c (3x3)]")
    check_close("||rho_c||_1 (FF)", trace_norm_mp(perm_mat_mp(rho_c, 3, 2, ("F", "F"))), mp.mpf(1))
    check_close("||rho_c^PT||_1 (FL)", trace_norm_mp(perm_mat_mp(rho_c, 3, 2, ("F", "L"))), mp.mpf(1))
    check_close("||R(rho_c)||_1 (HT)", trace_norm_mp(perm_mat_mp(rho_c, 3, 2, ("H", "T"))), mp.mpf(7) / 6)
    check_close("||rho_c||_2 (HH)", trace_norm_mp(perm_mat_mp(rho_c, 3, 2, ("H", "H"))), mp.mpf(1) / 2)
    check_close("||Lambda_HF(rho_c)||_1", trace_norm_mp(perm_mat_mp(rho_c, 3, 2, ("H", "F"))), mp.sqrt(3) / 2)
    check_close("||Lambda_FH(rho_c)||_1", trace_norm_mp(perm_mat_mp(rho_c, 3, 2, ("F", "H"))), mp.sqrt(3) / 2)

    # Block 2: rho_PT^(2) (2x2)
    rho_pt2 = mp.matrix([[2, 0, 0, 1], [0, 4, 0, 0], [0, 0, 0, 0], [1, 0, 0, 2]]) / 8
    print("[Block 2: rho_PT^(2) (2x2)]")
    check_close("||rho_PT^(2)||_1 (FF)", trace_norm_mp(perm_mat_mp(rho_pt2, 2, 2, ("F", "F"))), mp.mpf(1))
    check_close("||rho_PT^(2)^PT||_1 (FL)", trace_norm_mp(perm_mat_mp(rho_pt2, 2, 2, ("F", "L"))), (2 + mp.sqrt(5)) / 4)
    check_close("||R(rho_PT^(2))||_1 (HT)", trace_norm_mp(perm_mat_mp(rho_pt2, 2, 2, ("H", "T"))), (1 + 2 * mp.sqrt(2)) / 4)
    check_close("||rho_PT^(2)||_2 (HH)", trace_norm_mp(perm_mat_mp(rho_pt2, 2, 2, ("H", "H"))), mp.sqrt(mp.mpf(13) / 32))
    check_close("||Lambda_HF(rho_PT^(2))||_1", trace_norm_mp(perm_mat_mp(rho_pt2, 2, 2, ("H", "F"))), (mp.sqrt(5) + mp.sqrt(21)) / 8)
    check_close("||Lambda_FH(rho_PT^(2))||_1", trace_norm_mp(perm_mat_mp(rho_pt2, 2, 2, ("F", "H"))), (mp.sqrt(5) + mp.sqrt(21)) / 8)

    # Block 3: rho_2Bell (2^4)
    v = mp.zeros(16, 1)
    for a in (0, 1):
        for b in (0, 1):
            v[8 * a + 4 * b + 2 * a + b] = mp.mpf(1) / 2
    rho_2bell = v * v.T
    print("[Block 3: rho_2Bell (2^4)]")
    check_close("||R_ab x id(rho_2Bell)||_1", trace_norm_mp(perm_mat_mp(rho_2bell, 2, 4, ("H", "T", "F", "F"))), mp.mpf(2))
    check_close("||R_ab x T_e(rho_2Bell)||_1", trace_norm_mp(perm_mat_mp(rho_2bell, 2, 4, ("H", "T", "F", "L"))), mp.mpf(2))
    check_close("||R_(ac),(be)(rho_2Bell)||_1", trace_norm_mp(perm_mat_mp(rho_2bell, 2, 4, ("H", "T", "H", "T"))), mp.mpf(1))

    # Block 4: omega_4 (2^4)
    u0 = mp.zeros(16, 1); u0[0] = 1; u0[12] = 1
    u1 = mp.zeros(16, 1); u1[1] = 1; u1[14] = 1
    rho1 = (u0 * u0.T + u1 * u1.T) / 4
    sig_sep = mp.zeros(16, 16)
    for ab in range(4):
        sig_sep[4 * ab + 3, 4 * ab + 3] = mp.mpf(1) / 4
    omega4 = (mp.mpf(2) / 5) * rho1 + (mp.mpf(3) / 5) * sig_sep
    print("[Block 4: omega_4 (2^4)]")
    check_close("||R_ab x id_ce(omega_4)||_1", trace_norm_mp(perm_mat_mp(omega4, 2, 4, ("H", "T", "F", "F"))), mp.mpf(11) / 10)
    check_close("||R_ab x T_e(omega_4)||_1", trace_norm_mp(perm_mat_mp(omega4, 2, 4, ("H", "T", "F", "L"))), (7 + 2 * mp.sqrt(2)) / 10)

    # Block 5: rho_W(1/2) (2x2)
    rho_w = mp.matrix([[3, 0, 0, 2], [0, 1, 0, 0], [0, 0, 1, 0], [2, 0, 0, 3]]) / 8
    print("[Block 5: rho_W(1/2) (2x2)]")
    check_close("||R(rho_W(1/2))||_1 (HT)", trace_norm_mp(perm_mat_mp(rho_w, 2, 2, ("H", "T"))), mp.mpf(5) / 4)
    check_close("||rho_W(1/2)||_2 (HH)", trace_norm_mp(perm_mat_mp(rho_w, 2, 2, ("H", "H"))), mp.sqrt(7) / 4)
    check_close("||Lambda_HF(rho_W(1/2))||_1", trace_norm_mp(perm_mat_mp(rho_w, 2, 2, ("H", "F"))), mp.sqrt(14) / 4)
    check_close("||Lambda_FH(rho_W(1/2))||_1", trace_norm_mp(perm_mat_mp(rho_w, 2, 2, ("F", "H"))), mp.sqrt(14) / 4)

    # Block 6: locally filtered 3-qubit Shifts UPB state (ALL 64 configs)
    print("[Block 6: locally filtered 3-qubit Shifts UPB (ALL 64 configs)]")
    def outer_mp(a, b, c):
        vec = mp.matrix([x * y * z for x in a for y in b for z in c])
        return vec * vec.T

    P_upb = (
        outer_mp([1, 0], [1, 0], [1, 0])
        + (outer_mp([1, 1], [0, 1], [1, -1]) + outer_mp([0, 1], [1, -1], [1, 1]) + outer_mp([1, -1], [1, 1], [0, 1])) / 4
    )
    A_sh = 4 * (mp.eye(8) - P_upb)
    # Check unfiltered Shifts UPB state across all 3 single-realignment cuts against exact cubic roots
    rho_shifts = A_sh / 16
    f_cub = lambda x: x**3 - 32 * x**2 + 196 * x - 256
    cubic_roots = [mp.findroot(f_cub, x0) for x0 in (mp.mpf("1.8"), mp.mpf("5.6"), mp.mpf("24.6"))]
    assert abs(sum(cubic_roots) - 32) < mp.mpf("1e-100")
    assert abs(cubic_roots[0] * cubic_roots[1] * cubic_roots[2] - 256) < mp.mpf("1e-100")
    exact_unfilt = sum(mp.sqrt(r) for r in cubic_roots) / 8
    for ucfg in (("H", "T", "F"), ("F", "H", "T"), ("H", "F", "T")):
        check_close(f"||unfilt Shifts {''.join(ucfg)}||_1", trace_norm_mp(perm_mat_mp(rho_shifts, 2, 3, ucfg)), exact_unfilt)

    f_vec = [a * b * c for a in (2, 5) for b in (2, 1) for c in (2, 3)]
    B_sh = mp.matrix([[A_sh[i, j] * f_vec[i] * f_vec[j] for j in range(8)] for i in range(8)])
    tr_B = sum(B_sh[i, i] for i in range(8))
    assert tr_B == 3977
    rho_sh = B_sh / tr_B

    def canon3(c):
        sw_fl = lambda x: tuple({"F": "L", "L": "F"}.get(ch, ch) for ch in x)
        sw_ht = lambda x: tuple({"H": "T", "T": "H"}.get(ch, ch) for ch in x)
        return min(c, sw_fl(c), sw_ht(c), sw_fl(sw_ht(c)))

    orbit_vals = {}
    max_other_nonpt = mp.mpf(0)
    htf_val = None
    for cfg in product("FLHT", repeat=3):
        val = trace_norm_mp(perm_mat_mp(rho_sh, 2, 3, cfg))
        rep = canon3(cfg)
        if rep not in orbit_vals:
            orbit_vals[rep] = val
        else:
            assert abs(val - orbit_vals[rep]) < mp.mpf("1e-50")
        if cfg in (("H", "T", "F"), ("H", "T", "L"), ("T", "H", "F"), ("T", "H", "L")):
            assert val > mp.mpf("1.0167"), f"Expected >1 for {cfg}, got {val}"
            if htf_val is None:
                htf_val = val
        elif all(ch in "FL" for ch in cfg):
            diff_pt = abs(val - 1)
            assert diff_pt < mp.mpf("1e-50"), f"Expected PPT=1 for {cfg}, got {val}"
            if diff_pt > _MAX_CLOSED_ERR:
                _MAX_CLOSED_ERR = diff_pt
        else:
            assert val < mp.mpf("0.984"), f"Expected <0.984 for {cfg}, got {val}"
            if val > max_other_nonpt:
                max_other_nonpt = val
    print(f"  HTF/HTL/THF/THL (4 configs)        = {mp.nstr(htf_val, 15)} > 1 PASS")
    print(f"  PT/id (8 configs)                  = 1.00000000000000 PASS")
    print(f"  max other 52 non-PT configs        = {mp.nstr(max_other_nonpt, 15)} < 1 PASS")

    # Verify exact 4-qubit embedding of rho_c into (C^2 x C^2) x (C^2 x C^2)
    print("[Block 1 embedded in 4 qubits (C^4 x C^4)]")
    rho_c4 = mp.zeros(16, 16)
    map3 = [0, 1, 2]  # |00>, |01>, |10> inside C^4
    for i in range(3):
        for j in range(3):
            for k in range(3):
                for l in range(3):
                    rho_c4[4 * map3[i] + map3[j], 4 * map3[k] + map3[l]] = rho_c[3 * i + j, 3 * k + l]
    check_close("||2R_(12|34)(rho_c4)||_1 (HHTT)", trace_norm_mp(perm_mat_mp(rho_c4, 2, 4, ("H", "H", "T", "T"))), mp.mpf(7) / 6)
    check_close("||T_34(rho_c4)||_1 (FFLL)", trace_norm_mp(perm_mat_mp(rho_c4, 2, 4, ("F", "F", "L", "L"))), mp.mpf(1))

    print(f"MAX_CLOSED_FORM_ERR = {mp.nstr(_MAX_CLOSED_ERR, 4)}")
    print("HP_ALL_PASS")
    return _MAX_CLOSED_ERR


if __name__ == "__main__":
    main()
