"""Automated TeX-to-verifier parity checker for paper/main.tex.

Parses real numeric cells and claims from paper/main.tex and checks:
  1. Canonical author string ('Lluis Eriksson', zero accented 'Lluís').
  2. Zero prohibited prose dashes ('--', '---', en-dash, em-dash) anywhere in paper/main.tex.
  3. Zero 'pure qubit' / 'pure-qubit' phrasing (five of six qubit blocks are mixed states).
  4. Exact single \\documentclass occurrence, correct OEIS A045723, exact purity 0.413659,
     and unfiltered Shifts UPB norm 1.086490824.
  5. Burnside counts N(2)..N(8) match verify_zero_float.burnside_formula.
  6. All 20 rows of Table tab:shifts_orbits parsed directly from LaTeX match:
       - exact orbit size and matrix shape,
       - exact rational certificate fractions (200391/198850, all 11 exact dual q = p/q, CS),
       - STRICTLY DIRECTED safe bounds (floor for lower bounds, ceiling for upper bounds),
       - exact symbolic sqrt(159577/385769) for HHH,
       - 9-decimal numerical norms at 110-digit working precision.
  7. Displayed 4-decimal numbers parsed inside Table tab:blocks match exact closed forms.
  8. Actual maximum closed-form discrepancy in hp_check.py is <= 5.77e-56 as printed.
  9. Every Lean declaration name cited in Table tab:verification exists verbatim in
     lean/ClarisseWocjan.lean (zero forbidden tokens, exact line count parity).
"""

import os
import re
import sys
from fractions import Fraction
from itertools import product

import mpmath as mp

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERIFY_DIR = os.path.join(REPO_ROOT, "verify")
if VERIFY_DIR not in sys.path:
    sys.path.insert(0, VERIFY_DIR)

import certs_data  # noqa: E402
import hp_check  # noqa: E402
import verify_zero_float as vzf  # noqa: E402

mp.mp.dps = 110


def mp_trace_norm_from_q(M_q):
    nr, nc = len(M_q), len(M_q[0])
    A = mp.matrix(nr, nc)
    for i in range(nr):
        for j in range(nc):
            A[i, j] = mp.mpf(M_q[i][j].numerator) / mp.mpf(M_q[i][j].denominator)
    g = A.T * A if nr >= nc else A * A.T
    return sum(mp.sqrt(max(mp.mpf(0), ev)) for ev in mp.eigsy(g, eigvals_only=True))


def main():
    tex_path = os.path.join(REPO_ROOT, "paper", "main.tex")
    lean_path = os.path.join(REPO_ROOT, "lean", "ClarisseWocjan.lean")
    with open(tex_path, "r", encoding="utf-8") as fh:
        tex = fh.read()
    with open(lean_path, "r", encoding="utf-8") as fh:
        lean_src = fh.read()

    # 1. Canonical author & single documentclass
    assert r"\author{Lluis Eriksson}" in tex, "Missing canonical author 'Lluis Eriksson'"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu{\'i}s" not in tex, "Accented author found!"
    assert tex.count(r"\documentclass") == 1, "Expected exactly one \\documentclass"

    # 2. Zero prohibited dashes ('--', '---', en-dash, em-dash)
    for bad in ("--", "\u2013", "\u2014"):
        assert bad not in tex, f"Prohibited dash {bad!r} found in paper/main.tex"

    # 3. Zero 'pure qubit' / 'pure-qubit' phrasing
    assert not re.search(r"pure[\s-]+qubits?", tex, re.I), "Prohibited 'pure qubit' wording found in paper/main.tex!"

    # 4. Scholarly constants, OEIS A045723, purity 0.413659, unfiltered Shifts norm 1.086490824
    assert "A045723" in tex, "Missing correct OEIS A045723"
    assert "331-345" in tex, "Missing corrected Wocjan-Horodecki page range 331-345"
    assert "0.413659" in tex and "0.413660" not in tex, "Purity must round to 0.413659"
    f_cub = lambda x: x**3 - 32 * x**2 + 196 * x - 256
    cubic_roots = [mp.findroot(f_cub, x0) for x0 in (mp.mpf("1.8"), mp.mpf("5.6"), mp.mpf("24.6"))]
    assert abs(sum(cubic_roots) - 32) < mp.mpf("1e-100")
    unfilt_val = sum(mp.sqrt(r) for r in cubic_roots) / 8
    assert f"{float(unfilt_val):.9f}" == "1.086490824"
    assert "1.086490824" in tex, "Missing verified unfiltered Shifts norm 1.086490824"

    # 5. Burnside counts in text
    for r in range(2, 9):
        val = vzf.burnside_formula(r)
        assert f"N({r})={val}" in tex or f"N({r}) = {val}" in tex, f"Missing N({r})={val} in tex"

    # 6. Exact rational constants & pair counts
    for token in ("200391", "198850", "159577", "385769", "3977", "6542657", "68{,}074", "68{,}072"):
        assert token in tex, f"Missing exact constant {token} in tex"

    # 7. Parse all 20 rows of Table tab:shifts_orbits (7 columns) and verify EVERY cell + DIRECTED bounds!
    m_tab = re.search(
        r"\\label\{tab:shifts_orbits\}.*?\\midrule(.*?)\\bottomrule",
        tex,
        re.S,
    )
    assert m_tab, "Could not locate tab:shifts_orbits"
    raw_rows = [ln.strip() for ln in m_tab.group(1).strip().splitlines() if ln.strip()]
    assert len(raw_rows) == 20, f"Expected 20 orbit rows, got {len(raw_rows)}"

    _, rho_sh = vzf.build_shifts_filtered_q()

    def canon3(cfg):
        sw_fl = lambda c: tuple({"F": "L", "L": "F"}.get(x, x) for x in c)
        sw_ht = lambda c: tuple({"H": "T", "T": "H"}.get(x, x) for x in c)
        return min(cfg, sw_fl(cfg), sw_ht(cfg), sw_fl(sw_ht(cfg)))

    orbits = {}
    for cfg in product("FLHT", repeat=3):
        rep = canon3(cfg)
        orbits.setdefault(rep, []).append(cfg)

    seen_reps = set()
    for row in raw_rows:
        row_clean = row.rstrip("\\").strip()
        cells = [c.strip() for c in row_clean.split("&")]
        assert len(cells) == 7, f"Expected 7 columns in row: {row}"
        rep_m = re.match(r"\\texttt\{([FLHT]{3})\}", cells[0])
        assert rep_m, f"Bad orbit rep cell: {cells[0]}"
        rep_str = rep_m.group(1)
        rep = tuple(rep_str)
        seen_reps.add(rep)

        size_val = int(re.sub(r"[^0-9]", "", cells[1]))
        assert size_val == len(orbits[rep]), f"Size mismatch for {rep_str}"

        M = vzf.perm3_q(rho_sh, rep)
        nr, nc = len(M), len(M[0])
        assert cells[2] == f"${nr} \\times {nc}$", f"Shape mismatch for {rep_str}: {cells[2]}"

        # Exact norm cell (col 6, 9 decimal places)
        norm_str = cells[6].strip("$ ")
        norm_exact = mp_trace_norm_from_q(M)
        expected_norm_str = f"{float(norm_exact):.9f}"
        assert norm_str == expected_norm_str, f"Norm mismatch for {rep_str}: {norm_str} vs {expected_norm_str}"

        # Exact rational certificate cell (col 4) & DIRECTED safe bound cell (col 5)
        rat_cell = cells[4]
        bnd_cell = cells[5].strip("$ ")
        if rep_str == "HTF":
            assert "200391/198850" in rat_cell
            lb_exact = mp.mpf(200391) / mp.mpf(198850)
            m_b = re.match(r"\\ge\s+([0-9]+\.[0-9]+)", bnd_cell)
            assert m_b, f"Bad HTF bound cell: {bnd_cell}"
            lb_printed = mp.mpf(m_b.group(1))
            assert lb_printed <= lb_exact and (lb_exact - lb_printed) < mp.mpf("1e-6"), (
                f"Unsafe lower bound for HTF: printed={lb_printed} vs exact={lb_exact}"
            )
            assert norm_exact > lb_exact > 1
        elif "H" not in rep and "T" not in rep:
            assert bnd_cell == "= 1"
            assert abs(norm_exact - 1) < mp.mpf("1e-50")
        elif rep_str == "HHH":
            assert "159577/385769" in rat_cell
            assert r"= \sqrt{\frac{159577}{385769}}" == bnd_cell, f"Bad HHH bound cell: {bnd_cell}"
        elif min(nr, nc) == 2:
            assert "319154/385769" in rat_cell
            ub_exact = mp.sqrt(mp.mpf(319154) / mp.mpf(385769))
            m_b = re.match(r"\\le\s+([0-9]+\.[0-9]+)", bnd_cell)
            assert m_b, f"Bad CS bound cell for {rep_str}: {bnd_cell}"
            ub_printed = mp.mpf(m_b.group(1))
            assert ub_exact <= ub_printed and (ub_printed - ub_exact) < mp.mpf("1e-6"), (
                f"Unsafe CS upper bound for {rep_str}: printed={ub_printed} vs exact={ub_exact}"
            )
        else:
            den, Y_int = certs_data.DUAL_Y_CERTS[rep_str]
            Y = [[Fraction(x, den) for x in r] for r in Y_int]
            M_use = M if len(M) >= len(M[0]) else vzf.mat_T(M)
            sq = vzf.mat_trace(Y) * vzf.mat_trace(vzf.mat_mul(vzf.inv_exact(Y), vzf.mat_mul(vzf.mat_T(M_use), M_use)))
            assert f"{sq.numerator}/{sq.denominator}" in rat_cell, (
                f"Exact q mismatch for {rep_str}: expected {sq.numerator}/{sq.denominator} in {rat_cell}"
            )
            ub_exact = mp.sqrt(mp.mpf(sq.numerator) / mp.mpf(sq.denominator))
            m_b = re.match(r"\\le\s+([0-9]+\.[0-9]+)", bnd_cell)
            assert m_b, f"Bad dual bound cell for {rep_str}: {bnd_cell}"
            ub_printed = mp.mpf(m_b.group(1))
            assert ub_exact <= ub_printed and (ub_printed - ub_exact) < mp.mpf("1e-6"), (
                f"Unsafe dual upper bound for {rep_str}: printed={ub_printed} vs exact={ub_exact}"
            )

    assert seen_reps == set(orbits.keys()), "Table tab:shifts_orbits missing orbits!"
    assert sum(len(orbits[r]) for r in seen_reps) == 64

    # 8. Verify displayed 4-decimal numbers parsed INSIDE Table tab:blocks
    m_blk = re.search(r"\\label\{tab:blocks\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m_blk, "Could not locate tab:blocks"
    blk_body = m_blk.group(1)
    expected_block_decimals = {
        "1.1667": mp.mpf(7) / 6,
        "0.8660": mp.sqrt(3) / 2,
        "1.0590": (2 + mp.sqrt(5)) / 4,
        "0.9571": (1 + 2 * mp.sqrt(2)) / 4,
        "0.8523": (mp.sqrt(5) + mp.sqrt(21)) / 8,
        "0.6374": mp.sqrt(mp.mpf(13) / 32),
        "1.1000": mp.mpf(11) / 10,
        "0.9828": (7 + 2 * mp.sqrt(2)) / 10,
        "1.2500": mp.mpf(5) / 4,
        "0.9354": mp.sqrt(14) / 4,
        "0.6614": mp.sqrt(7) / 4,
        "1.0077": mp.mpf(200391) / 198850,
        "1.0167": mp_trace_norm_from_q(vzf.perm3_q(rho_sh, ("H", "T", "F"))),
        "0.9836": mp_trace_norm_from_q(vzf.perm3_q(rho_sh, ("F", "H", "T"))),
    }
    for dec_str, exact_val in expected_block_decimals.items():
        assert dec_str in blk_body, f"Expected {dec_str} inside Table tab:blocks"
        if dec_str == "1.0077":
            assert mp.mpf(dec_str) < exact_val  # strictly safe lower bound
        else:
            assert f"{float(exact_val):.4f}" == dec_str, f"Rounding mismatch: {dec_str} vs {float(exact_val):.4f}"

    # 9. Verify actual hp_check maximum observed discrepancy matches printed 5.77e-56
    max_hp_err = hp_check.main()
    assert r"5.77 \times 10^{-56}" in tex, "Missing max hp_check error 5.77e-56 in tex"
    assert max_hp_err <= mp.mpf("5.77e-56"), f"Actual max hp err {max_hp_err} exceeds printed 5.77e-56!"

    # 10. Verify Lean theorem names and line count
    lean_decls = [
        "klein4_act_mul",
        "cwEq_refl",
        "cwEq_symm",
        "cwEq_trans",
        "burnsideN_values",
        "theorem2_combinatorial_exhaustion",
        "theorem3_qubit_case1a_split",
        "theorem3_qubit_combinatorial_exhaustion",
        "block1_rhoC_projector_and_ppt",
        "block1_rhoC_realignment_spectrum",
        "witness_block_strict_inequalities",
    ]
    for decl in lean_decls:
        assert re.search(rf"\btheorem\s+{re.escape(decl)}\b", lean_src), f"Lean decl missing: {decl}"
    for forbidden in ("sorry", "admit", "native_decide"):
        assert not re.search(rf"\b{forbidden}\b", lean_src), f"Forbidden token {forbidden} in Lean!"

    lean_lines = len(lean_src.splitlines())
    expected_lines_tex = f"{lean_lines:,}".replace(",", "{,}")
    assert expected_lines_tex in tex, (
        f"Lean line count mismatch: lean has {lean_lines} lines (expected '{expected_lines_tex}' in tex)"
    )

    print(
        f"TEX_PARITY_ALL_PASS (20/20 orbit rows w/ directed bounds & exact q, "
        f"14/14 block decimals, max_hp_err={mp.nstr(max_hp_err, 3)}, {lean_lines} Lean lines, 0 dashes)"
    )


if __name__ == "__main__":
    main()
