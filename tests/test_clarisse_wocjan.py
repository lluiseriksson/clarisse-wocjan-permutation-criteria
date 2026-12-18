"""Pytest verification suite with adversarial negative controls for Clarisse-Wocjan (2006).

Runs under `pytest -W error` and tests:
  1. AST zero-float audit (0, 0, 0) on verify_zero_float.py and certs_data.py.
  2. Exact Theorem 1 Burnside count and S_{2r}/T mod tau bijection.
  3. Exact rational building-block certificates (Blocks 1-6) and exhaustive pairs.
  4. High-precision 50-digit mpmath verification (hp_check.py).
  5. Adversarial negative controls:
       - Sharpness failure at (r=2, d=2): PPT => ||R(rho)||_1 <= 1 on 200 random 2x2 PPT states.
       - Primal contraction certificate sensitivity (perturbed W fails LDL^T PD check).
       - Dual matrix Cauchy-Schwarz sensitivity (perturbed Y fails PD or bound < 1).
       - Equivalence-class invariance of ||Lambda_C(rho)||_1 under Z2 x Z2 swaps.
       - Tensor-product multiplicativity including rectangular factors.
"""

import os
import sys
from fractions import Fraction
from itertools import product

import numpy as np
import pytest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERIFY_DIR = os.path.join(REPO_ROOT, "verify")
if VERIFY_DIR not in sys.path:
    sys.path.insert(0, VERIFY_DIR)

import certs_data  # noqa: E402
import hp_check  # noqa: E402
import verify_zero_float as vzf  # noqa: E402


def _apply_cw_numpy(rho, roles, dims):
    """Apply the Clarisse-Wocjan permutation map Lambda_C to a dense numpy density matrix."""
    r = len(dims)
    shape = tuple(dims) + tuple(dims)
    T = rho.reshape(shape)
    row_axes = []
    col_axes = []
    for i, role in enumerate(roles):
        if role == "F":
            row_axes.append(i)
            col_axes.append(i + r)
        elif role == "L":
            row_axes.append(i + r)
            col_axes.append(i)
        elif role == "H":
            row_axes.append(i)
            row_axes.append(i + r)
        elif role == "T":
            col_axes.append(i)
            col_axes.append(i + r)
        else:
            raise ValueError(f"Unknown role {role}")
    perm = tuple(row_axes + col_axes)
    nrows = int(np.prod([shape[a] for a in row_axes])) if row_axes else 1
    ncols = int(np.prod([shape[a] for a in col_axes])) if col_axes else 1
    return np.transpose(T, perm).reshape((nrows, ncols))


def _trace_norm_np(M):
    return float(np.sum(np.linalg.svd(M, compute_uv=False)))


def test_ast_zero_float_strict():
    for fname in ("verify_zero_float.py", "certs_data.py"):
        fpath = os.path.join(VERIFY_DIR, fname)
        assert vzf.audit_zero_float(fpath) == (0, 0, 0)


def test_theorem1_bijection_and_burnside():
    vzf.verify_theorem1_bijection()
    expected = {2: 2, 3: 6, 4: 22, 5: 70, 6: 251, 7: 889, 8: 3298}
    for r, val in expected.items():
        assert vzf.burnside_formula(r) == val


def test_all_six_exact_blocks_and_pairs():
    vzf.verify_block1_rho_c()
    vzf.verify_block2_rho_pt2()
    vzf.verify_block3_2bell()
    vzf.verify_block4_omega4()
    vzf.verify_block5_werner()
    vzf.verify_block6_shifts_filtered()
    vzf.verify_all_ordered_pairs()


def test_high_precision_50_digits():
    hp_check.main()


def test_negative_control_r2_d2_ppt_implies_realignment_le_1():
    """Adversarial control: at (r=2, d=2), every PPT state is separable so ||R(rho)||_1 <= 1."""
    rng = np.random.default_rng(20261218)
    # Generate 200 random 2x2 PPT states via convex mixtures of product states
    # and random Wishart states projected onto PPT (by averaging with partial transpose
    # when needed or filtering).
    ppt_checked = 0
    # 100 exact separable states (mixture of 6 random pure product states)
    for _ in range(100):
        rho = np.zeros((4, 4), dtype=np.complex128)
        weights = rng.dirichlet(np.ones(6))
        for w in weights:
            a = rng.normal(size=2) + 1j * rng.normal(size=2)
            b = rng.normal(size=2) + 1j * rng.normal(size=2)
            a /= np.linalg.norm(a)
            b /= np.linalg.norm(b)
            v = np.kron(a, b)
            rho += w * np.outer(v, v.conj())
        pt = _apply_cw_numpy(rho, ("F", "L"), (2, 2))
        eigs_pt = np.linalg.eigvalsh(pt)
        assert np.min(eigs_pt) >= -1e-12
        r_norm = _trace_norm_np(_apply_cw_numpy(rho, ("H", "T"), (2, 2)))
        assert r_norm <= 1.0 + 1e-12
        ppt_checked += 1

    # 100 random general 2x2 states that happen to be PPT (rejection sampled)
    while ppt_checked < 200:
        G = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
        rho = G @ G.conj().T
        rho /= np.trace(rho)
        pt = _apply_cw_numpy(rho, ("F", "L"), (2, 2))
        if np.min(np.linalg.eigvalsh(pt)) >= -1e-12:
            r_norm = _trace_norm_np(_apply_cw_numpy(rho, ("H", "T"), (2, 2)))
            assert r_norm <= 1.0 + 1e-12
            ppt_checked += 1

    # Confirm the reverse direction still holds at (r=2, d=2) via rho_PT^(2)
    rho_pt2 = np.array(
        [
            [0.25, 0.0, 0.0, 0.125],
            [0.0, 0.5, 0.0, 0.0],
            [0.0, 0.0, 0.0, 0.0],
            [0.125, 0.0, 0.0, 0.25],
        ],
        dtype=np.float64,
    )
    assert _trace_norm_np(_apply_cw_numpy(rho_pt2, ("F", "L"), (2, 2))) > 1.05
    assert _trace_norm_np(_apply_cw_numpy(rho_pt2, ("H", "T"), (2, 2))) < 0.96


def test_negative_control_primal_contraction_sensitivity():
    """Perturbing PRIMAL_HTF_W upward breaks I_8 - W^T W > 0 and is rejected by ldlt_pd_exact."""
    denom = Fraction(certs_data.PRIMAL_HTF_DENOM)
    W_valid = [[Fraction(x) / denom for x in row] for row in certs_data.PRIMAL_HTF_W]
    I8 = vzf.mat_eye(8)
    ok_valid, _ = vzf.ldlt_pd_exact(vzf.mat_sub(I8, vzf.mat_mul(vzf.mat_T(W_valid), W_valid)))
    assert ok_valid

    # Scale W by 105/100 so operator norm exceeds 1
    W_bad = vzf.mat_scale(Fraction(105, 100), W_valid)
    ok_bad, _ = vzf.ldlt_pd_exact(vzf.mat_sub(I8, vzf.mat_mul(vzf.mat_T(W_bad), W_bad)))
    assert not ok_bad


def test_negative_control_dual_cs_sensitivity():
    """Breaking positive definiteness or replacing Y with I_n fails the exact dual check."""
    _, rho_s = vzf.build_shifts_filtered_q()
    sample_key = next(iter(certs_data.DUAL_Y_CERTS.keys()))
    den_s, Y_int = certs_data.DUAL_Y_CERTS[sample_key]
    Y_valid = [[Fraction(x, den_s) for x in row] for row in Y_int]
    ok_valid, _ = vzf.ldlt_pd_exact(Y_valid)
    assert ok_valid

    # 1. Negate top-left diagonal entry -> not PD
    Y_not_pd = [row[:] for row in Y_valid]
    Y_not_pd[0][0] = -Y_not_pd[0][0]
    ok_not_pd, _ = vzf.ldlt_pd_exact(Y_not_pd)
    assert not ok_not_pd

    # 2. Naive Y = I_n fails Tr(I)*Tr(M^T M) < 1 on at least one certified orbit
    naive_failures = 0
    for key in certs_data.DUAL_Y_CERTS:
        M = vzf.perm3_q(rho_s, tuple(key))
        if len(M) < len(M[0]):
            M = vzf.mat_T(M)
        ncols = len(M[0])
        mtm = vzf.mat_mul(vzf.mat_T(M), M)
        naive_sq = Fraction(ncols) * vzf.mat_trace(mtm)
        if naive_sq >= 1:
            naive_failures += 1
    assert naive_failures > 0


def test_klein4_equivalence_invariance_and_multiplicativity():
    """Verify Z2 x Z2 swap invariance and tensor-product multiplicativity (including rectangular)."""
    rng = np.random.default_rng(42)

    def random_state(dim):
        G = rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))
        rho = G @ G.conj().T
        return rho / np.trace(rho)

    # 1. Z2 x Z2 invariance on random 3-qubit state across all balanced configs
    rho3 = random_state(8)
    swap_fl = {"F": "L", "L": "F", "H": "H", "T": "T"}
    swap_ht = {"F": "F", "L": "L", "H": "T", "T": "H"}
    for roles in product("FLHT", repeat=3):
        if roles.count("H") != roles.count("T"):
            continue
        base = _trace_norm_np(_apply_cw_numpy(rho3, roles, (2, 2, 2)))
        r_fl = tuple(swap_fl[x] for x in roles)
        r_ht = tuple(swap_ht[x] for x in roles)
        r_both = tuple(swap_fl[swap_ht[x]] for x in roles)
        for eq_r in (r_fl, r_ht, r_both):
            val = _trace_norm_np(_apply_cw_numpy(rho3, eq_r, (2, 2, 2)))
            assert abs(val - base) < 1e-12

    # 2. Tensor-product multiplicativity including rectangular factors (H, F) x (T, L)
    rhoA = random_state(4)
    rhoB = random_state(4)
    rhoAB = np.kron(rhoA, rhoB)
    # Global roles ("H", "F", "T", "L"): factor 1 gets ("H", "F") (8x2 rectangular!),
    # factor 2 gets ("T", "L") (2x8 rectangular!).
    n_global = _trace_norm_np(_apply_cw_numpy(rhoAB, ("H", "F", "T", "L"), (2, 2, 2, 2)))
    n_A = _trace_norm_np(_apply_cw_numpy(rhoA, ("H", "F"), (2, 2)))
    n_B = _trace_norm_np(_apply_cw_numpy(rhoB, ("T", "L"), (2, 2)))
    assert abs(n_global - n_A * n_B) < 1e-12
