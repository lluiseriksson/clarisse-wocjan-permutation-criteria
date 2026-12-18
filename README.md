# Unconditional Resolution of the Clarisse-Wocjan Conjecture on Independent Permutation Separability Criteria

Author: **Lluis Eriksson**

Companion verification suite and formalization for the complete, unconditional resolution of the conjecture of L. Clarisse and P. Wocjan (*Quantum Inf. Comput.* **6**(3), 277-288, 2006; `arXiv:quant-ph/0504160`) on independent multipartite permutation separability criteria.

## Main Results

1. **Theorem 1 ($\mathbb{Z}_2 \times \mathbb{Z}_2$ Classification, Burnside Count, and Factorization Laws):** Exact bijection between Clarisse-Wocjan Theorem 3 equivalence classes on $r \ge 2$ parties and $\mathbb{Z}_2 \times \mathbb{Z}_2$-orbits of balanced 4-partitions $(F,L,H,T)$ of $\{1,\dots,r\}$ with $|H|=|T|$, giving $N(r) = \frac{1}{4}[\binom{2r}{r} + 2^r + \binom{r}{r/2}\mathbf{1}_{r\text{ even}}] - 1$, rectangular tensor-product multiplicativity, and pure-state Schmidt-sum factorization.
2. **Theorem 2 (Complete All-$r$ Proof for $d \ge 3$):** For every $r \ge 2$, every local dimension $d \ge 3$, and every ordered pair $(C_1, C_2)$ of distinct non-trivial criteria, an explicit state supported on at most 4 active parties built from 4 fixed exact-rational building blocks padded with $|0\rangle\langle 0|$ satisfies $\|\Lambda_{C_1}(\rho)\|_1 > 1$ and $\|\Lambda_{C_2}(\rho)\|_1 \le 1$.
3. **Theorem 3 (Sharp Local-Dimension Dichotomy):** $d_{\min}^{\mathrm{op}}(2) = 3$, whereas $d_{\min}^{\mathrm{op}}(r) = 2$ for every $r \ge 3$: qubit-only systems $(\mathbb{C}^2)^{\otimes r}$ (with mixed density matrices) achieve full ordered-pair operational independence across all $N(r)$ criteria for every $r \ge 3$ via 6 fixed exact-rational qubit building blocks, including a locally filtered 3-qubit Shifts UPB state certified across all 64 configurations.

## Five-Layer Verification Suite

| Layer | Files | Scope |
|---|---|---|
| 1. Exact $\mathbb{Q}$ (zero float) | `verify/verify_zero_float.py`, `verify/certs_data.py` | Syntactic AST audit `(0,0,0)`; full $S_{2r}$ permutation-coset bijection ($r=2,3,4$: $24$, $720$, $40{,}320$ perms); Burnside counts ($r=2..6$); exact spectral & primal/dual certificates for Blocks 1 through 6 (all 64 configs of $\rho_{\mathrm{Shifts}}^{\mathrm{filt}}$) and unfiltered Shifts UPB; exhaustive ordered pairs for Thm 2 ($68,074$ pairs) and Thm 3 ($68,072$ pairs). |
| 2. High precision | `verify/hp_check.py` | 110-digit working precision (`mpmath`), confirming all closed-form norms, 4-qubit embedding of $\rho_c$, unfiltered Shifts UPB, and 8 PPT/id norms of $\rho_{\mathrm{Shifts}}^{\mathrm{filt}}$ to max observed discrepancy $5.77 \times 10^{-56} < 10^{-50}$, plus evaluating all 64 configs of $\rho_{\mathrm{Shifts}}^{\mathrm{filt}}$. |
| 3. Unit & adversarial tests | `tests/test_clarisse_wocjan.py` | `pytest -W error` (8 tests) including negative controls for $(r,d)=(2,2)$ PPT dominance, perturbed primal $W$, perturbed dual $Y$, $V_4$-invariance, and rectangular multiplicativity. |
| 4. Lean 4.36.0 (`Init`-only) | `lean/ClarisseWocjan.lean`, `lean/AuditAxioms.lean` | Universal all-$r$ combinatorial exhaustion for Theorems 2 and 3, Klein four-group laws, Burnside values, and exact integer $\rho_c$/inequality certificates (`-DwarningAsError=true`, verified axiom footprint $\{\texttt{propext}\} \subsetneq \{\texttt{propext}, \texttt{Quot.sound}\}$). |
| 5. Paper & parity | `paper/main.tex`, `verify/check_tex_parity.py`, `verify/make_figures.py` | Publication manuscript, `mpmath` figures, and automated TeX-to-verifier cell and directed-bound parity check. |

## Quickstart

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
python verify/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean
```
