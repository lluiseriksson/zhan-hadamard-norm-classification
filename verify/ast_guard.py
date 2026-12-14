#!/usr/bin/env python3
"""Strict AST guard verifying zero float literals, zero float calls, zero float imports."""
import ast
import sys
from pathlib import Path

FORBIDDEN_IMPORTS = {
    "math", "cmath", "numpy", "scipy", "mpmath", "sympy",
    "decimal", "statistics", "random", "flint",
}
FORBIDDEN_CALLS = {"float", "complex", "Decimal"}


def audit_file(path: Path) -> tuple[int, int, int, list[str]]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    float_literals = 0
    float_calls = 0
    float_imports = 0
    details: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
            details.append(f"line {node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                float_calls += 1
                details.append(f"line {node.lineno}: forbidden call {node.func.id}")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                float_calls += 1
                details.append(f"line {node.lineno}: forbidden attr call {node.func.attr}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in FORBIDDEN_IMPORTS:
                    float_imports += 1
                    details.append(f"line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in FORBIDDEN_IMPORTS:
                float_imports += 1
                details.append(f"line {node.lineno}: forbidden from-import {node.module}")

    return float_literals, float_calls, float_imports, details


def main() -> int:
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "verify_zero_float.py"
    fl, fc, fi, details = audit_file(target)
    print(f"AST_AUDIT {target.name}: ({fl}, {fc}, {fi})")
    for d in details:
        print("  VIOLATION:", d)
    if (fl, fc, fi) != (0, 0, 0):
        return 1
    print("AST_ZERO_FLOAT_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
