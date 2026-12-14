"""
Pytest verification suite (including adversarial negative controls) for:
  "Complete Classification of Xingzhi Zhan's Hadamard Product Norm Conjecture"
"""
from fractions import Fraction
from pathlib import Path
import subprocess
import sys

import numpy as np
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import ast_guard
import verify_zero_float as vzf


def zhan_matrices(A: np.ndarray, B: np.ndarray):
    C = A * B
    M1 = C @ C.conj().T
    U = np.abs(A) ** 2
    V = np.abs(B) ** 2
    M2 = U @ V.T
    return M1, M2


def schatten_p(M: np.ndarray, p: float) -> float:
    sv = np.linalg.svd(M, compute_uv=False)
    if np.isinf(p):
        return float(sv[0])
    return float(np.sum(sv ** p) ** (1.0 / p))


def ky_fan(M: np.ndarray, k: int) -> float:
    sv = np.linalg.svd(M, compute_uv=False)
    return float(np.sum(sv[:k]))


def test_ast_zero_float_guard():
    target = REPO_ROOT / "verify" / "verify_zero_float.py"
    fl, fc, fi, details = ast_guard.audit_file(target)
    assert (fl, fc, fi) == (0, 0, 0), f"AST guard failed: {details}"


def test_zero_float_script_passes():
    res = subprocess.run(
        [sys.executable, str(REPO_ROOT / "verify" / "verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "ZERO_FLOAT_ALL_PASS" in res.stdout


def test_hp_check_passes():
    res = subprocess.run(
        [sys.executable, str(REPO_ROOT / "verify" / "hp_check.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in res.stdout


def test_positive_all_integers_complex():
    rng = np.random.default_rng(2026)
    for n in [2, 3, 4, 5, 6]:
        for _ in range(30):
            A = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
            B = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
            M1, M2 = zhan_matrices(A, B)
            for p in [1, 2, 3, 4, 5, 6, float("inf")]:
                assert schatten_p(M1, p) <= schatten_p(M2, p) * (1.0 + 1e-11)


def test_dim2_all_ky_fan_and_schatten():
    rng = np.random.default_rng(101)
    for _ in range(100):
        A = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        B = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        M1, M2 = zhan_matrices(A, B)
        assert ky_fan(M1, 1) <= ky_fan(M2, 1) * (1.0 + 1e-12)
        assert ky_fan(M1, 2) <= ky_fan(M2, 2) * (1.0 + 1e-12)
        for p in [1.1, 1.5, 2.5, 3.7]:
            assert schatten_p(M1, p) <= schatten_p(M2, p) * (1.0 + 1e-12)


def test_dim3_complex_phase_transition():
    rng = np.random.default_rng(303)
    # Must hold for all p >= 2 on complex 3x3
    for _ in range(100):
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        B = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        M1, M2 = zhan_matrices(A, B)
        for p in [2.0, 2.05, 2.5, 2.95, 3.5, 5.2]:
            assert schatten_p(M1, p) <= schatten_p(M2, p) * (1.0 + 1e-11)


def test_nonneg_fixed_dim_phase_transition():
    rng = np.random.default_rng(404)
    # For fixed n=4 and nonnegative A, B >= 0: holds for p >= 3 (and p in {1, 2})
    for _ in range(100):
        A = rng.exponential(size=(4, 4)) * (rng.random((4, 4)) < 0.7)
        B = rng.exponential(size=(4, 4)) * (rng.random((4, 4)) < 0.7)
        M1, M2 = zhan_matrices(A, B)
        if np.trace(M2) == 0:
            continue
        for p in [1.0, 2.0, 3.0, 3.1, 3.5, 4.7]:
            assert schatten_p(M1, p) <= schatten_p(M2, p) * (1.0 + 1e-11)


def test_noninteger_refutations_all_intervals():
    # Verify explicit nonnegative path-bidiagonal counterexamples in (d-1, d) for d=2,3,4,5
    configs = [(2, 1.5, 0.6), (3, 2.5, 0.5), (4, 3.5, 0.25), (5, 4.5, 0.2)]
    for d, p, t in configs:
        n = d + 1
        Xd = np.zeros((n, d))
        for j in range(d):
            Xd[j, j] = 1.0
            Xd[j + 1, j] = 1.0
        R = np.hstack([Xd, np.eye(n, 1) * t])
        S = np.hstack([Xd, np.eye(n)[:, -1:] * t])
        M1, M2 = zhan_matrices(R, S)
        assert schatten_p(M1, p) > schatten_p(M2, p)
        # Adversarial boundary control: AT THE INTEGER ENDPOINTS d-1 and d, inequality MUST hold!
        assert schatten_p(M1, d - 1) <= schatten_p(M2, d - 1) * (1.0 + 1e-12)
        assert schatten_p(M1, d) <= schatten_p(M2, d) * (1.0 + 1e-12)


def test_ky_fan_all_intermediate_k_and_universal_bound():
    R0 = np.array([[0.0, 1.0, 1.0], [1.0, 0.0, 0.0], [1.0, 1.0, 0.0]])
    S0 = np.array([[0.0, 1.0, 0.0], [1.0, 0.0, 1.0], [1.0, 1.0, 0.0]])
    for n in range(3, 8):
        for k in range(2, n):
            R = np.zeros((n, n))
            S = np.zeros((n, n))
            for idx in range(k - 2):
                R[idx, idx] = 2.0
                S[idx, idx] = 2.0
            R[k - 2 : k + 1, k - 2 : k + 1] = R0
            S[k - 2 : k + 1, k - 2 : k + 1] = S0
            M1, M2 = zhan_matrices(R, S)
            ratio = ky_fan(M1, k) / ky_fan(M2, k)
            assert ratio > 1.0
            assert ratio <= min(k, n / k) + 1e-12
            # Adversarial boundary control: k=1 and k=n MUST satisfy <= 1
            assert ky_fan(M1, 1) <= ky_fan(M2, 1) * (1.0 + 1e-12)
            assert ky_fan(M1, n) <= ky_fan(M2, n) * (1.0 + 1e-12)


def test_adversarial_negative_control_ast_guard_detects_float(tmp_path):
    """Adversarial control: AST guard must reject any file with float literal, call, or numpy import."""
    bad_file = tmp_path / "bad_float.py"
    bad_file.write_text("import numpy as np\nx = 1.5\ny = float(2)\n", encoding="utf-8")
    fl, fc, fi, _ = ast_guard.audit_file(bad_file)
    assert (fl, fc, fi) == (1, 1, 1)


def test_adversarial_negative_control_equality_separation():
    """Adversarial control: X_sign achieves equality at m=2 yet strict inequality at m=3."""
    X = np.array([[0.0, 1.0, -1.0], [1.0, -1.0, 0.0], [-1.0, 0.0, 1.0]])
    M1, M2 = zhan_matrices(X, np.abs(X))
    assert np.isclose(schatten_p(M1, 2), schatten_p(M2, 2), rtol=0, atol=1e-12)
    assert schatten_p(M1, 3) < schatten_p(M2, 3) - 0.1
    # Proportional column scaling preserves equality for ALL m
    D = np.diag([2.0, 3.0, 5.0])
    M1_eq, M2_eq = zhan_matrices(np.abs(X) @ D, np.abs(X))
    for m in [1, 2, 3, 4, 5]:
        assert np.isclose(schatten_p(M1_eq, m), schatten_p(M2_eq, m), rtol=1e-12)


def test_adversarial_negative_control_bisect_rejects_bad_bracket():
    """Adversarial control: bisect_root must fail if endpoints do not bracket a sign change."""
    cp = [Fraction(-1), Fraction(7), Fraction(-11), Fraction(1)]
    with pytest.raises(AssertionError):
        vzf.bisect_root(cp, Fraction(0), Fraction(81, 400))


def test_dim3_modulus_complete_classification():
    """Verify M_3(C) modulus inequality ||X||_q <= |||X|||_q fails on [1, 2) and (2, 4), holds on {2} u [4, inf]."""
    # [1, 2): zero-padded 2x2 Hadamard
    H = np.array([[1.0, 1.0, 0.0], [1.0, -1.0, 0.0], [0.0, 0.0, 0.0]])
    for q in [1.0, 1.25, 1.5, 1.9]:
        assert schatten_p(H, q) > schatten_p(np.abs(H), q)
    # (2, 4): X_sign
    X = np.array([[0.0, 1.0, -1.0], [1.0, -1.0, 0.0], [-1.0, 0.0, 1.0]])
    for q in [2.1, 2.5, 3.0, 3.5, 3.9]:
        assert schatten_p(X, q) > schatten_p(np.abs(X), q)
    # {2} u [4, inf]: holds on random complex 3x3
    rng = np.random.default_rng(777)
    for _ in range(50):
        Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        for q in [2.0, 4.0, 4.5, 5.3, 7.0, float("inf")]:
            assert schatten_p(Z, q) <= schatten_p(np.abs(Z), q) * (1.0 + 1e-11)


def test_signed_cycle_equality_hierarchy():
    """Verify E_{m+1}(m+1) < E_m(m+1) via signed (2m+2)-cycle witnesses for m = 2, 3, 4."""
    for m in [2, 3, 4]:
        n = m + 1
        A = np.zeros((n, n))
        for i in range(n):
            A[i, i] = 1.0
            A[i, (i + 1) % n] = 1.0 if i < n - 1 else -1.0
        M1, M2 = zhan_matrices(A, np.abs(A))
        for k in range(1, m + 1):
            assert np.isclose(schatten_p(M1, k), schatten_p(M2, k), rtol=1e-12)
        assert schatten_p(M1, m + 1) < schatten_p(M2, m + 1) - 1e-6


def test_exact_4vector_moment_witness():
    """Verify exact integer 4-vector witness a=(458,336,109,97), b=(470,255,252,23)."""
    a = np.array([458, 336, 109, 97], dtype=float)
    b = np.array([470, 255, 252, 23], dtype=float)
    assert np.sum(a) == np.sum(b) == 1000.0
    for m in range(2, 15):
        assert np.sum(a ** m) < np.sum(b ** m)
    assert np.sum(a ** 3.5) > np.sum(b ** 3.5)
