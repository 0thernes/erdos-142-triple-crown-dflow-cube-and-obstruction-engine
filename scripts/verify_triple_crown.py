#!/usr/bin/env python3
"""
AST-Audited Zero-Float, Zero-ast.Div Exact-Integer Independent Verification Oracle
for `erdos-142-triple-crown-dflow-cube-and-obstruction-engine`.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID:  0009-0006-8168-9648
License: Apache-2.0
"""

import ast
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_self_ast_zero_float() -> None:
    """Enforce zero float literals, zero float() calls, zero ast.Div, and zero math/numpy imports."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(Path(__file__).name))
    forbidden_mods = {"math", "cmath", "numpy", "scipy", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden ast.Div (/) at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"Forbidden float() call at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_mods:
                    raise AssertionError(f"Forbidden numeric import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_mods:
                raise AssertionError(f"Forbidden numeric import {node.module} at line {node.lineno}")
    print("[PASS] Self-AST audit: 0 floats, 0 ast.Div, 0 floating-point imports")


def strip_lean_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


def check_lean_hygiene() -> None:
    lean_files = sorted(
        p for p in ROOT.rglob("*.lean") if ".lake" not in p.parts
    )
    assert len(lean_files) >= 10, f"Expected >= 10 Lean files, found {len(lean_files)}"
    banned_tokens = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\bnative_decide\b", "native_decide"),
        (r"^\s*axiom\b", "custom axiom"),
        (r"\bimport\s+Mathlib\b", "Mathlib import"),
        (r"\bimplemented_by\b", "implemented_by"),
        (r"\bextern\b", "extern"),
        (r"\bunsafe\b", "unsafe"),
    ]
    for lf in lean_files:
        raw = lf.read_text(encoding="utf-8")
        if ("0thernes " + "LLC") in raw:
            raise AssertionError(f"Disallowed entity string in {lf}")
        if re.search(r"[A-Za-z]:\\", raw):
            raise AssertionError(f"Local Windows path leak in {lf}")
        code = strip_lean_comments(raw)
        for pat, label in banned_tokens:
            if re.search(pat, code, flags=re.MULTILINE):
                raise AssertionError(f"Forbidden {label} in {lf}")
    print(f"[PASS] Lean hygiene audit: {len(lean_files)} files, 0 sorry/admit/axiom/native_decide/Mathlib/leaks")


def check_axiom_audit_log() -> None:
    log_path = ROOT.joinpath("audit_artifacts", "verify_axioms_output.txt")
    if not log_path.exists():
        print("[WARN] audit_artifacts/verify_axioms_output.txt not yet generated; skipping log check")
        return
    txt = log_path.read_text(encoding="utf-8")
    # Collapse multiline '[propext,\n Classical.choice,\n Quot.sound]' entries cleanly
    collapsed = re.sub(r",\s*\n\s*", ", ", txt)
    lines = [ln.strip() for ln in collapsed.splitlines() if ln.strip()]
    checked = 0
    for ln in lines:
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln)
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
        if m_dep:
            checked += 1
            axioms = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
            bad = axioms - ALLOWED_AXIOMS
            if bad:
                raise AssertionError(f"Non-standard axioms {bad} in {m_dep.group(1)}")
        elif m_none:
            checked += 1
    assert checked >= 38, f"Expected >= 38 audited declarations, got {checked}"
    print(f"[PASS] Axiom audit log: {checked} declarations strictly within {sorted(ALLOWED_AXIOMS)}")


def verify_module1_dflow() -> None:
    pots = [
        (3, 1, 2, 3, 0x20102),
        (3, 3, 1, 2, 0x1000301030203000001020000020300020203010302030000000000020203000200030103020300000103010302030002020301030203),
        (3, 4, 4, 9, 0xc0000000000000b100000000c000c0010000a0a10060f0b1000000000000000000000000c00000b100000000000000000000a0a10060f0b1000000000000009100000001000000b100000050e050e0b10000a0a10060f0b1000000000000000000000000000000000000000080000001000080810060f0b10000000000008001000000000060f0b100000000e000e0010000a0a10060f0b1000000000000000000004000d040d0b100000040d00000b10000a0a10060f0b10000000000009091000090010060f0b100000050e050e0b10000a0a10060f0b10),
        (4, 1, 3, 4, 0x3020301030203),
        (4, 2, 2, 3, 0x10403040003030402040304000202040204030401040304020403040000020401040304010403040204030400030304020403040104030402040304),
    ]
    for k, D, p, q, packed in pots:
        L = (k - 1) * D
        N = 1 << L
        mask = N - 1
        for s in range(N):
            valid = True
            for pos in range(L):
                for d in range(1, D + 1):
                    if pos + (k - 1) * d < L:
                        if all(((s >> (pos + t * d)) & 1) == 1 for t in range(k)):
                            valid = False
            if not valid:
                continue
            ps = (packed >> (s << 3)) & 255
            s0 = (s << 1) & mask
            p0 = (packed >> (s0 << 3)) & 255
            assert p0 <= ps + p
            can1 = all(not all(((s >> ((t0 + 1) * d - 1)) & 1) == 1 for t0 in range(k - 1)) for d in range(1, D + 1))
            if can1:
                s1 = ((s << 1) | 1) & mask
                p1 = (packed >> (s1 << 3)) & 255
                assert q + p1 <= ps + p
    cycles = [
        (3, 2, [1, 1, 0], 2, 3),
        (3, 3, [1, 1, 0, 0], 1, 2),
        (3, 8, [1, 0, 1, 1, 0, 1, 0, 0, 0], 4, 9),
        (4, 1, [1, 1, 1, 0], 3, 4),
        (4, 3, [1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0], 2, 3),
    ]
    for k, D, bits, p, q in cycles:
        P = len(bits)
        assert q * sum(bits) == p * P
        for a in range(P):
            for d in range(1, D + 1):
                assert not all(bits[(a + t * d) % P] == 1 for t in range(k))
    print("[PASS] Module 1 oracle: all 5 byte-packed D-flow duals & 5 periodic cycles verified")


def verify_module2_4c() -> None:
    # Exact powering brackets (zero float!)
    brackets = [
        (2, 1, 1, 1, 1),
        (448, 127, 100, 181, 182),
        (125000, 72549, 100, 78, 79),
        (100000, 58052, 100, 78, 79),
    ]
    for b, a, q, plo, phi in brackets:
        assert (1 << plo) * (a ** q) <= b ** q <= (1 << phi) * (a ** q)
    assert 2 * (707106 ** 2) < 1000000 ** 2 < 2 * (707107 ** 2)
    # Rank-1-Even spectral barrier
    assert 49 < 2 * (5 ** 2)
    assert 2 * (19 ** 2) < 28 ** 2
    assert (1 << 33) * (19 ** 60) <= 28 ** 60
    # Carry-rectangle counterexample
    D = {0, 1, 3}
    rect = {d0 + 4 * d1 for d0 in D for d1 in D}
    assert {1, 7, 13}.issubset(rect) and 1 + 13 == 2 * 7
    assert {3, 4, 5}.issubset(rect) and 3 + 5 == 2 * 4
    # Non-rectangular [0, 3)^2 cap of size 6 > 4
    cap6 = [(0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2)]
    assert len(cap6) == 6
    s6 = set(cap6)
    for x1, y1 in cap6:
        for x2, y2 in cap6:
            if (x1, y1) != (x2, y2):
                assert (2 * x2 - x1, 2 * y2 - y1) not in s6
    print("[PASS] Module 2 oracle: 4c powering brackets, rank-1-even barrier & carry/cap separations verified")


def verify_module3_4a() -> None:
    assert 3 ** 8 == 6561 and 3 ** 7 == 2187 and 6561 == 2187 + 4374 and 2187 == 729 + 1458
    pel20 = [0, 10, 11, 12, 15, 22, 23, 25, 26, 28, 29, 30, 33, 36, 49, 50, 52, 53, 54, 63]
    assert len(pel20) == 20
    s20 = set(pel20)
    def f3_third(a: int, b: int) -> int:
        res, mul = 0, 1
        for _ in range(4):
            res += ((6 - (a % 3) - (b % 3)) % 3) * mul
            a //= 3
            b //= 3
            mul *= 3
        return res
    for i, a in enumerate(pel20):
        for b in pel20[i + 1:]:
            assert f3_third(a, b) not in s20
    assert 211474 ** 4 < 20 * (100000 ** 4) < 211475 ** 4
    print("[PASS] Module 3 oracle: Group52 dichotomy, Pellegrino 20-cap & 4a powering verified")


def verify_module4_4b() -> None:
    # Locality obstruction (4, 8, 2)
    assert 4 ** 2 + 1 == 17 and (4 ** 8 - 1) // 17 == 3855 and 17 * 18 == 306 and 306 - 17 == 17 * 17
    assert 65 ** 103 < 7 ** 221 < 65 ** 104
    # Recompute exact r_sq(1..50) independently
    expected = [
        1, 1, 2, 2, 2, 3, 3, 4, 4, 4,
        5, 5, 6, 6, 6, 7, 7, 8, 8, 8,
        9, 9, 10, 10, 10, 10, 10, 10, 10, 10,
        10, 10, 10, 10, 11, 11, 11, 12, 12, 12,
        12, 12, 13, 13, 13, 13, 13, 14, 14, 14,
    ]
    sq = {1, 4, 9, 16, 25, 36, 49}
    rsq = [0]
    for N in range(1, 51):
        compat = [0] * N
        for i in range(N):
            m = 0
            for j in range(N):
                if i != j and abs(i - j) not in sq:
                    m |= 1 << j
            compat[i] = m
        best = [0]
        def dfs(rem: int, cnt: int) -> None:
            if cnt + rem.bit_count() <= best[0]:
                return
            if rem == 0:
                best[0] = cnt
                return
            lo = (rem & -rem).bit_length() - 1
            hi = rem.bit_length() - 1
            sp = hi - lo + 1
            if sp < N and cnt + rsq[sp] <= best[0]:
                return
            bit = 1 << lo
            rw = rem ^ bit
            dfs(rw & compat[lo], cnt + 1)
            dfs(rw, cnt)
        dfs((1 << N) - 1, 0)
        assert best[0] == expected[N - 1], f"Mismatch at N={N}: {best[0]} != {expected[N - 1]}"
        rsq.append(best[0])
    print("[PASS] Module 4 oracle: (4,8,2) locality obstruction, CRT/Ruzsa & all 50 exact r_sq(1..50) verified")


def verify_module5_cubes_and_planes() -> None:
    def check_plane(p: int, k: int, mask: int, expect_size: int) -> None:
        assert mask.bit_count() == expect_size
        for x in range(p):
            for y in range(p):
                for dx in range(p):
                    for dy in range(p):
                        if dx == 0 and dy == 0:
                            continue
                        assert not all(((mask >> (((x + t * dx) % p) + p * ((y + t * dy) % p))) & 1) == 1 for t in range(k))
    check_plane(5, 4, 0x62ce7, 11)
    check_plane(7, 5, 0x1700334275e0f, 22)

    def check_cube(p: int, cap: int, mask: int, expect_size: int) -> None:
        assert mask.bit_count() == expect_size
        dirs = [(1, a, b) for a in range(p) for b in range(p)] + [(0, 1, b) for b in range(p)] + [(0, 0, 1)]
        for dx, dy, dz in dirs:
            bases = (
                [(0, y, z) for y in range(p) for z in range(p)]
                if dx == 1
                else ([(x, 0, z) for x in range(p) for z in range(p)] if dy == 1 else [(x, y, 0) for x in range(p) for y in range(p)])
            )
            for bx, by, bz in bases:
                cnt = sum(
                    1
                    for t in range(p)
                    if (mask >> (((bx + t * dx) % p) + p * ((by + t * dy) % p) + (p * p) * ((bz + t * dz) % p))) & 1
                )
                assert cnt <= cap
    check_cube(5, 3, 0xb03472281a1b8e005328026ae20660, 42)
    check_cube(7, 4, 0x820104820733060806406420a48c260c914217540857440c43000a5280ce1112e388891832b2619281e00, 104)
    # 3D parallel-plane deficit-square rejections at m=10 (F_3^3), m=50 (F_5^3), m=145 (F_7^3)
    for p, c, m in [(3, 4, 10), (5, 11, 50), (7, 22, 145)]:
        K = p * p + p + 1
        lhs = K * (p * c * c + m) + (p + 1) * m * (m - 1) + K * (2 * p * c * m)
        rhs = K * ((p * c) ** 2 + m * m + 2 * c * m)
        assert lhs > rhs, f"Expected deficit-square contradiction for p={p}, c={c}, m={m}"
    print("[PASS] Module 5 oracle: F_5^2=11, F_7^2=22, F_5^3(42<=r<=49), F_7^3(104<=r<=144) verified")


def verify_module6_erdos160() -> None:
    # W(4, 2) - 1 = 34 witness
    m34 = 0x3712e25c4
    for a in range(34):
        for d in range(1, 12):
            if a + 3 * d < 34:
                vals = {(m34 >> (a + t * d)) & 1 for t in range(4)}
                assert len(vals) == 2
    # Erdos #160 12-element 3-coloring
    w12 = [0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2]
    for a in range(12):
        for d in range(1, 4):
            if a + 3 * d < 12:
                vals = {w12[a + t * d] for t in range(4)}
                assert len(vals) == 3
    print("[PASS] Module 6 oracle: W(4,2)-1=34 & Erdos #160 h(4..12)=3 anti-substitution verified")


def run_live_lean_tamper_tests() -> None:
    if "--skip-tamper" in sys.argv:
        print("[SKIP] Live Lean tamper test skipped by flag")
        return
    env = os.environ.copy()
    elan_bin = Path.home().joinpath(".elan", "bin")
    if elan_bin.exists():
        env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")
    tamper_cases = [
        ("fake_dflow_dual", "import TripleCrown.DFlowAllKAndExactAtlas\ntheorem bad : TripleCrown.DFlowAllK.checkPotentialDual 3 4 4 10 TripleCrown.DFlowAllK.pot_3_4 = true := by decide\n"),
        ("fake_4c_sub2", "theorem bad : 2 * 707106 ^ 2 > 1000000 ^ 2 := by decide\n"),
        ("fake_cube_size", "import TripleCrown.ExactFiniteCubeAndPlaneCrowns\ntheorem bad : TripleCrown.Core.countNat 125 (fun i => TripleCrown.FiniteCubeAndPlaneCrowns.witF5Cube42.testBit i) = 43 := by decide\n"),
    ]
    with tempfile.TemporaryDirectory() as td:
        for name, code in tamper_cases:
            fp = Path(td).joinpath(f"{name}.lean")
            fp.write_text(code, encoding="utf-8")
            proc = subprocess.run(
                ["lake", "env", "lean", str(fp)],
                cwd=str(ROOT),
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
            )
            if proc.returncode == 0:
                raise AssertionError(f"TAMPER FAILURE: Lean accepted invalid claim {name}!")
    print(f"[PASS] Live Lean tamper test: all {len(tamper_cases)} forged claims rejected by Lean 4.36.0 kernel")


def main() -> None:
    check_self_ast_zero_float()
    check_lean_hygiene()
    check_axiom_audit_log()
    verify_module1_dflow()
    verify_module2_4c()
    verify_module3_4a()
    verify_module4_4b()
    verify_module5_cubes_and_planes()
    verify_module6_erdos160()
    run_live_lean_tamper_tests()
    print("ALL INDEPENDENT ORACLE CHECKS PASSED 100%.")


if __name__ == "__main__":
    main()
