# Complete Classification of Xingzhi Zhan's Hadamard Product Norm Conjecture

Companion code, zero-float exact-Q certificates, 60-digit `mpmath` checks, `pytest` suite, pure `Init`-only Lean 4.36.0 formalization, and manuscript (`paper/main.tex`, `paper/main.pdf`) for:

> **Complete Classification of Xingzhi Zhan's Hadamard Product Norm Conjecture across All Dimensions, Schatten Classes, and Ky Fan Norms** (Lluís Eriksson, December 2026)

## Main Results

We completely resolve Xingzhi Zhan's 2007 conjecture (Kun Du, *Linear and Multilinear Algebra* **58**(2), 2010, pp. 235 to 238):
$$\|(A \circ B)(A \circ B)^*\| \le \|(A \circ \bar{A})(B \circ \bar{B})^*\|$$
across all dimensions $n \ge 1$, all Schatten $p$-norms ($p \in [1, \infty]$), and all Ky Fan $k$-norms ($1 \le k \le n$):

1. **Global Schatten-$p$ Classification:** Holds for all $n \ge 1$ and all $A, B \in M_n(\mathbb{C})$ (and equally on $M_n(\mathbb{R}_{\ge 0})$) **if and only if** $p \in \mathbb{N} \cup \{\infty\}$, with complete equality characterization for every integer $m \ge 2$ and polynomial blowup $\ge c_p n^{\gamma_p} \to \infty$ for every non-integer $p \in (1, \infty) \setminus \mathbb{N}$.
2. **Exact Fixed-Dimension Phase Diagrams:** Holds for all unitarily invariant norms when $n \le 2$; for every fixed $n \ge 2$ on $M_n(\mathbb{R}_{\ge 0})$ **if and only if** $p \in \{1, \dots, n-2\} \cup [n-1, \infty]$; and for $n = 3$ on all complex matrices $M_3(\mathbb{C})$ **if and only if** $p \in \{1\} \cup [2, \infty]$.
3. **Complete Ky Fan $k$-Norm Classification:** Holds on $M_n(\mathbb{C})$ (and $M_n(\mathbb{R}_{\ge 0})$) **if and only if** $k \in \{1, n\}$, with explicit minimal $3 \times 3$ witnesses in $\{0, \pm 1\}$ (ratio $6/5$) and $\{0, 1\}$, all-$(n, k)$ direct-sum refutations, polynomial blowup $\ge (27/25)^{r/3}$ at $n = 3^r, k = 2^r$, and universal upper bound $\min(k, n/k) \le \sqrt{n}$.

## Verification Layers

- **Zero-float exact-Q (`verify/verify_zero_float.py`):** AST signature `(0, 0, 0)` verified by `verify/ast_guard.py`; certifies `C1` through `C8` over `fractions.Fraction` only.
- **High-precision (`verify/hp_check.py`):** 60-digit `mpmath` verification of the Stieltjes resolvent integral, first-order derivatives, direct-sum Ky Fan refutations, and dimension-3 complex bounds.
- **Test suite (`tests/test_zhan.py`):** `pytest -W error` including adversarial negative controls.
- **Lean 4.36.0 (`lean/ZhanHadamard.lean`, `lean/AuditAxioms.lean`):** Pure `Init`-only formalization (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, 20 audited theorems with axioms within `{propext, Quot.sound}`).

## Quick Run

```bash
python3 verify/ast_guard.py verify/verify_zero_float.py
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean AuditAxioms.lean
```
