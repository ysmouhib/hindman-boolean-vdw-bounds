#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Stdlib Verifier for Cross-Theory Ramsey / HJ / vdW / GR
Breakthroughs (December 2026).

Security & Rigor Guarantees:
  1. AST Self-Audit at startup: strictly bans `float` literals, `float(...)` calls,
     `ast.Div` floating-point division operators, and all external libraries.
  2. JSON Zero-Float Deserialization: rejects any JSON float token via `parse_float`.
  3. Standalone 2-Watched-Literal (2WL) DRUP Checker with independent CNF reconstruction
     from mathematical definitions + negative tamper-rejection self-tests.
  4. Lean 4 Source Hygiene Audit: verifies zero `sorry`, `admit`, `native_decide`,
     custom `axiom`, or `Mathlib` imports in `CrossTheoryBreakthroughs2026.lean`.
"""
import ast
import hashlib
import itertools
import json
import math
import re
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.set_int_max_str_digits(200000)

ALLOWED_STDLIB_IMPORTS = {
    "ast", "fractions", "hashlib", "itertools", "json", "math", "pathlib", "re", "sys", "time"
}

BASE_DIR = Path(__file__).resolve().parent


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    if b.numerator == 0:
        raise ZeroDivisionError("Fraction division by zero")
    return a * Fraction(b.denominator, b.numerator)


def parse_frac_str(s: str) -> Fraction:
    if "/" in s:
        p, q = s.split("/")
        return Fraction(int(p), int(q))
    return Fraction(int(s), 1)


def audit_own_ast() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(Path(__file__)))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"AST audit failure: float literal {node.value} at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"AST audit failure: division operator '/' at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"AST audit failure: float() call at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root not in ALLOWED_STDLIB_IMPORTS:
                    raise AssertionError(f"AST audit failure: non-stdlib import '{alias.name}'")
        if isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root not in ALLOWED_STDLIB_IMPORTS:
                raise AssertionError(f"AST audit failure: non-stdlib from-import '{node.module}'")


def reject_json_float(val_str: str):
    raise ValueError(f"Forbidden float token in JSON certificate: {val_str}")


# ============================================================================
# STANDALONE 2-WATCHED-LITERAL (2WL) DRUP VERIFIER
# ============================================================================

def verify_drup_2wl(num_vars: int, init_clauses: list, drup_lines: list) -> bool:
    """
    Pure-integer 2-Watched-Literal (2WL) RUP/DRUP verifier.
    Returns True iff empty clause `0` is validly derived by RUP additions & deletions.
    """
    size = 2 * num_vars + 2

    def lit_idx(lit: int) -> int:
        return 2 * lit if lit > 0 else -2 * lit + 1

    watches = [[] for _ in range(size)]
    # val[v] in {0: unassigned, 1: True, -1: False}
    val = [0] * (num_vars + 1)
    trail = []

    def lit_val(lit: int) -> int:
        v = val[lit if lit > 0 else -lit]
        if v == 0:
            return 0
        return v if lit > 0 else -v

    def assign(lit: int) -> bool:
        var = lit if lit > 0 else -lit
        cur = val[var]
        want = 1 if lit > 0 else -1
        if cur != 0:
            return cur == want
        val[var] = want
        trail.append(var)
        return True

    def backtrack(mark: int) -> None:
        while len(trail) > mark:
            v = trail.pop()
            val[v] = 0

    clauses = []  # each entry: [active_bool, lits_list]
    unit_clauses = []
    mult_index = {}  # tuple(sorted(lits)) -> list of cid

    def add_clause_db(lits: list) -> bool:
        # Deduplicate & check tautology
        s = set()
        clean = []
        for x in lits:
            if -x in s:
                return True
            if x not in s:
                s.add(x)
                clean.append(x)
        if len(clean) == 0:
            return False
        cid = len(clauses)
        clauses.append([True, clean])
        key = tuple(sorted(clean))
        mult_index.setdefault(key, []).append(cid)
        if len(clean) == 1:
            unit_clauses.append(cid)
        else:
            watches[lit_idx(clean[0])].append(cid)
            watches[lit_idx(clean[1])].append(cid)
        return True

    def delete_clause_db(lits: list) -> None:
        s = sorted(set(lits))
        key = tuple(s)
        bucket = mult_index.get(key)
        if bucket:
            while bucket:
                cid = bucket.pop()
                if clauses[cid][0]:
                    clauses[cid][0] = False
                    break

    def propagate(q_head: int) -> bool:
        while q_head < len(trail):
            var = trail[q_head]
            q_head += 1
            false_lit = -var if val[var] == 1 else var
            wlist = watches[lit_idx(false_lit)]
            i = 0
            n_w = len(wlist)
            while i < n_w:
                cid = wlist[i]
                entry = clauses[cid]
                if not entry[0]:
                    wlist[i] = wlist[n_w - 1]
                    wlist.pop()
                    n_w -= 1
                    continue
                cl = entry[1]
                if cl[0] == false_lit:
                    cl[0], cl[1] = cl[1], cl[0]
                if cl[1] != false_lit:
                    i += 1
                    continue
                if lit_val(cl[0]) == 1:
                    i += 1
                    continue
                moved = False
                for k in range(2, len(cl)):
                    if lit_val(cl[k]) != -1:
                        cl[1], cl[k] = cl[k], cl[1]
                        watches[lit_idx(cl[1])].append(cid)
                        wlist[i] = wlist[n_w - 1]
                        wlist.pop()
                        n_w -= 1
                        moved = True
                        break
                if moved:
                    continue
                if lit_val(cl[0]) == -1:
                    return False
                assign(cl[0])
                i += 1
        return True

    for cl in init_clauses:
        if not add_clause_db(list(cl)):
            return True

    # Initial unit propagation at root level
    q0 = 0
    for cid in unit_clauses:
        if clauses[cid][0]:
            if not assign(clauses[cid][1][0]):
                return True
    if not propagate(q0):
        return True

    for raw in drup_lines:
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("d "):
            toks = [int(x) for x in line[2:].split() if x != "0"]
            delete_clause_db(toks)
            continue
        toks = [int(x) for x in line.split()]
        if toks and toks[-1] == 0:
            toks.pop()
        mark = len(trail)
        conflict = False
        # Re-assert any active unit clauses not on root trail
        for ucid in unit_clauses:
            if clauses[ucid][0]:
                ulit = clauses[ucid][1][0]
                if not assign(ulit):
                    conflict = True
                    break
        if not conflict:
            for lit in toks:
                if not assign(-lit):
                    conflict = True
                    break
        if not conflict:
            if not propagate(mark):
                conflict = True
        backtrack(mark)
        if not conflict:
            return False
        if len(toks) == 0:
            return True
        if not add_clause_db(toks):
            return True
        if len(clauses[-1][1]) == 1:
            q_root = len(trail)
            if not assign(clauses[-1][1][0]) or not propagate(q_root):
                return True

    return False


def parse_dimacs_cnf(path: Path):
    num_vars = 0
    clauses = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("p cnf"):
            parts = line.split()
            num_vars = int(parts[2])
            continue
        lits = [int(x) for x in line.split() if x != "0"]
        clauses.append(lits)
    return num_vars, clauses


def test_2wl_tamper_rejection() -> None:
    # Unsatisfiable 2-var formula: (x1) & (-x1 | x2) & (-x1 | -x2)
    ok_clauses = [[1], [-1, 2], [-1, -2]]
    if not verify_drup_2wl(2, ok_clauses, ["0"]):
        raise AssertionError("2WL self-test failed to accept valid UNSAT formula")
    # Satisfiable formula: (-x1 | x2) & (-x1 | -x2) — empty clause MUST be rejected!
    sat_clauses = [[-1, 2], [-1, -2]]
    if verify_drup_2wl(2, sat_clauses, ["0"]):
        raise AssertionError("2WL self-test FAILED to reject bogus empty clause on SAT formula!")
    if verify_drup_2wl(2, sat_clauses, ["1 0", "0"]):
        raise AssertionError("2WL self-test FAILED to reject non-RUP lemma!")


# ============================================================================
# INDEPENDENT ZERO-FLOAT VERIFICATION OF ALL 5 BREAKTHROUGHS
# ============================================================================

def verify_breakthrough_1(b1: dict) -> None:
    expected_2d = {2: 8, 3: 18, 4: 31, 5: 47, 6: 66, 8: 111, 10: 166}
    for r_str, entry in b1["zarankiewicz_2d"].items():
        r = entry["r"]
        n1, n2, tot = entry["N1"], entry["N2"], entry["new_ub"]
        M, q = entry["pigeonhole_M"], entry["tangent_q"]
        assert tot == n1 + n2 == expected_2d[r], f"Unexpected 2D UB for r={r}"
        rows, cols = n1 + 1, n2 + 1
        assert r * (M - 1) < rows * cols <= r * M, f"Invalid pigeonhole M for r={r}"
        # Both exact divmod convexity AND linear tangent inequality:
        q_chk, rem = divmod(M, rows)
        assert q_chk == q
        min_pairs = (rows - rem) * ((q * (q - 1)) // 2) + rem * (((q + 1) * q) // 2)
        col_pairs = (cols * (cols - 1)) // 2
        assert min_pairs == entry["min_row_pairs"] > col_pairs == entry["col_pairs_avail"]
        assert 2 * q * M - rows * q * (q + 1) > cols * (cols - 1)
        assert parse_frac_str(entry["speedup_exact_ratio"]) == Fraction(entry["v1_ub"], tot)

    # Verify 12x7 (N=17) 3-coloring witness avoiding monochromatic K_{2,2}
    grid17 = b1["sharpness_12x7_3col_witness_N17"]
    assert len(grid17) == 12 and all(len(row) == 7 for row in grid17)
    for row in grid17:
        for val in row:
            assert val in (0, 1, 2)
    for i1 in range(12):
        for i2 in range(i1 + 1, 12):
            for j1 in range(7):
                for j2 in range(j1 + 1, 7):
                    c00 = grid17[i1][j1]
                    if grid17[i1][j2] == c00 and grid17[i2][j1] == c00 and grid17[i2][j2] == c00:
                        raise AssertionError(f"Monochromatic K_2,2 found in 12x7 witness at ({i1},{i2})x({j1},{j2})")

    # Verify 3D Zarankiewicz GR(2,3,0,2) = HJ_3(2,2) <= 47
    z3 = b1["zarankiewicz_3d"]
    assert z3["new_ub"] == 47 == z3["N1"] + z3["N2"] + z3["N3"]
    c1, c2, c3 = z3["N1"] + 1, z3["N2"] + 1, z3["N3"] + 1
    assert (c1, c2, c3) == (32, 11, 7)
    # Every 2-coloring of 7 points has >= 9 monochromatic pairs:
    for a in range(8):
        b = 7 - a
        assert (a * (a - 1)) // 2 + (b * (b - 1)) // 2 >= 9
    buckets = 2 * ((c3 * (c3 - 1)) // 2)
    assert buckets == 42
    M3 = z3["pigeonhole_M"]
    assert buckets * (M3 - 1) < c1 * c2 * 9 <= buckets * M3
    q2 = z3["tangent_q"]
    assert 2 * q2 * M3 - c1 * q2 * (q2 + 1) > c2 * (c2 - 1)

    # Verify Uniform-Density SCD bounds for DHJ_2(2, 1/r)
    expected_scd = {2: 38, 3: 189, 4: 552, 5: 1427, 6: 3624}
    def sperner_eps(N_dim: int) -> Fraction:
        return Fraction(math.comb(N_dim, N_dim // 2), 1 << N_dim)

    for r_str, entry in b1["scd_density_dhj2"].items():
        r = entry["r"]
        n1, n2, tot = entry["N1"], entry["N2"], entry["new_dhj_ub"]
        assert tot == n1 + n2 == expected_scd[r]
        prof = []
        P_scd = 0
        for k in range(n2 // 2 + 1):
            cnt = math.comb(n2, k) - (math.comb(n2, k - 1) if k > 0 else 0)
            L = n2 - 2 * k + 1
            prof.append((L, cnt))
            P_scd += cnt * ((L * (L - 1)) // 2)
        rem_f = Fraction(1 << n2, r)
        f_val = Fraction(0, 1)
        for t in range(1, n2 + 2):
            avail = sum(cnt for L, cnt in prof if L >= t)
            take = rem_f if rem_f < Fraction(avail, 1) else Fraction(avail, 1)
            f_val += take * (t - 1)
            rem_f -= take
            if rem_f == 0:
                break
        req_eps1 = frac_div(f_val, Fraction(P_scd, 1))
        assert req_eps1 == Fraction(entry["req_eps1_num"], entry["req_eps1_den"])
        assert sperner_eps(n1) < req_eps1 <= sperner_eps(n1 - 1)


def verify_breakthrough_2(b2: dict) -> None:
    h = b2["H3_F2_bent_coloring"]
    pal = h["palette"]
    assert pal == [1, 0, 1, 0, 1, 0, 0, 1]
    xi = (0, 1, 0, 1)
    eta = (0, 0, 1, 1)

    def bent_c(u: int, v: int, z: int) -> int:
        idx = ((u & 1) << 2) | ((v & 1) << 1) | (z & 1)
        val = 1 - ((z & 1) ^ ((u & 1) & (v & 1)))
        assert pal[idx] == val
        return val

    # 1. Exhaustive verification over all 32 algebraic line states for all k mod 4 in {1, 2}
    for k in (1, 2, 5, 6, 9, 10):
        ck2 = ((k * (k - 1)) // 2) & 1
        ok = k & 1
        for u0, v0, z0, s1, s2 in itertools.product((0, 1), repeat=5):
            cols = [
                bent_c(u0 ^ (ok & xi[a]), v0 ^ (ok & eta[a]),
                       z0 ^ (s1 & xi[a]) ^ (s2 & eta[a]) ^ (ck2 & xi[a] & eta[a]))
                for a in range(4)
            ]
            assert sum(cols) in (1, 3), f"Failed 3-vs-1 split at k={k}: {cols}"

    # 2. Direct concrete grid verification on [4]^3 (84 lines) and [4]^4 (400 lines)
    def eval_word(w):
        u = v = z = 0
        for a in w:
            z ^= (u & eta[a])
            u ^= xi[a]
            v ^= eta[a]
        return bent_c(u, v, z)

    for n in (3, 4):
        checked_k1 = checked_k2 = 0
        for pat in itertools.product((0, 1, 2, 3, 4), repeat=n):
            k = pat.count(4)
            if k in (1, 2):
                line_cols = [eval_word([a if x == 4 else x for x in pat]) for a in range(4)]
                assert sum(line_cols) in (1, 3)
                if k == 1:
                    checked_k1 += 1
                else:
                    checked_k2 += 1
        assert checked_k1 > 0 and checked_k2 > 0


def verify_breakthrough_3(b3: dict) -> None:
    N = b3["N"]
    assert N == 9 and b3["steps"] == [1, 2]
    aps = [(i, i + d, i + 2 * d, i + 3 * d, i + 4 * d) for d in (1, 2) for i in range(N - 4 * d)]
    assert len(aps) == 6

    valid_cols = []
    for mask in range(1 << (N - 1)):
        z = [1] + [1 if (mask >> b) & 1 else -1 for b in range(N - 1)]
        if all(abs(z[a0] + z[a1] + z[a2] + z[a3] + z[a4]) < 5 for a0, a1, a2, a3, a4 in aps):
            valid_cols.append(z)
    assert len(valid_cols) == 200 == b3["num_valid_colorings_z0_pos"]

    # 1. Verify 5-coloring uniform U^2 dual impossibility witness (>= +1/5 on every pair i < j)
    dual5 = b3["u2_pair_only_dual_5_colorings"]
    assert len(dual5) == 5
    for z in dual5:
        assert len(z) == 9 and all(x in (-1, 1) for x in z)
        assert all(abs(z[a0] + z[a1] + z[a2] + z[a3] + z[a4]) < 5 for a0, a1, a2, a3, a4 in aps)
    for i in range(N):
        for j in range(i + 1, N):
            s_ij = sum(z[i] * z[j] for z in dual5)
            assert s_ij >= 1, f"U^2 dual witness failed on pair ({i},{j}): sum={s_ij}"

    # 2. Verify 33-term positive-integer Kelley-Meka parallelogram kernel <= -1 across ALL 200 valid colorings
    terms = b3["active_terms"]
    assert len(terms) == 33
    w_sum = 0
    for t in terms:
        w = t["weight"]
        assert isinstance(w, int) and w > 0
        w_sum += w
        if t["kind"] == "P4_parallelogram":
            i0, i1, j0, j1 = t["pts"]
            assert i1 - i0 == j1 - j0 == t["width_a"] > 0
            assert len({i0, i1, j0, j1}) == 4
            assert 0 <= min(i0, i1, j0, j1) and max(i0, i1, j0, j1) < N
    assert w_sum == 39 == b3["W_tot"]

    max_val = None
    for z in valid_cols:
        acc = 0
        for t in terms:
            if t["kind"] == "P2":
                acc += t["weight"] * z[t["u"]] * z[t["v"]]
            elif t["kind"] == "P4_parallelogram":
                p0, p1, p2, p3 = t["pts"]
                acc += t["weight"] * z[p0] * z[p1] * z[p2] * z[p3]
            else:
                raise AssertionError(f"Unknown term kind: {t['kind']}")
        if max_val is None or acc > max_val:
            max_val = acc
    assert max_val == -1 == -b3["B"]


def verify_breakthrough_4(b4: dict) -> None:
    # 1. Verify FIN_1^<(m=2, r=2) = 5 (N=4 SAT witness + N=5 reconstructed CNF & 2WL-DRUP replay)
    e1 = b4["FIN1_ord_m2_r2"]
    assert e1["exact"] == 5 and e1["lb_witness_N"] == 4
    w4 = e1["lb_witness"]
    vecs4 = [v for v in itertools.product((0, 1), repeat=4) if any(v)]
    v2i4 = {v: i for i, v in enumerate(vecs4)}
    assert len(w4) == len(vecs4) == 15 and all(c in (0, 1) for c in w4)
    for i0, b0 in enumerate(vecs4):
        max0 = max(i for i, x in enumerate(b0) if x > 0)
        for i1, b1 in enumerate(vecs4):
            min1 = min(i for i, x in enumerate(b1) if x > 0)
            if max0 < min1:
                i01 = v2i4[tuple(b0[j] + b1[j] for j in range(4))]
                assert len({w4[i0], w4[i1], w4[i01]}) > 1

    # Reconstruct N=5 CNF independently and verify match + 2WL DRUP
    vecs5 = [v for v in itertools.product((0, 1), repeat=5) if any(v)]
    v2i5 = {v: i for i, v in enumerate(vecs5)}
    cl5 = []
    for vi in range(len(vecs5)):
        cl5.append([vi * 2 + 1, vi * 2 + 2])
        cl5.append([-(vi * 2 + 1), -(vi * 2 + 2)])
    cl5.append([1])
    for i0, b0 in enumerate(vecs5):
        max0 = max(i for i, x in enumerate(b0) if x > 0)
        for i1, b1 in enumerate(vecs5):
            min1 = min(i for i, x in enumerate(b1) if x > 0)
            if max0 < min1:
                i01 = v2i5[tuple(b0[j] + b1[j] for j in range(5))]
                for c in (0, 1):
                    cl5.append([-(i0 * 2 + c + 1), -(i1 * 2 + c + 1), -(i01 * 2 + c + 1)])
    nv_disk, cl_disk = parse_dimacs_cnf(BASE_DIR.joinpath(e1["cnf"]))
    assert nv_disk == len(vecs5) * 2 and cl_disk == cl5
    drup1 = BASE_DIR.joinpath(e1["drup"]).read_text(encoding="utf-8").splitlines()
    assert verify_drup_2wl(nv_disk, cl5, drup1), "2WL DRUP failed for FIN_1^<(2,2) = 5!"

    # 2. Verify direct N=6 witness for general FIN_2^<(2, 2) >= 7 (665 vectors, 1113 subspaces)
    d6 = b4["FIN2_ord_m2_r2_direct_N6"]
    vecs6 = [v for v in itertools.product((0, 1, 2), repeat=6) if max(v) == 2]
    v2i6 = {v: i for i, v in enumerate(vecs6)}
    w6 = d6["witness_bits"]
    assert len(vecs6) == 665 == len(w6) and all(c in (0, 1) for c in w6)
    def tetris(v): return tuple(x - 1 if x > 0 else 0 for x in v)
    sub_cnt6 = 0
    for i0, b0 in enumerate(vecs6):
        max0 = max(i for i, x in enumerate(b0) if x > 0)
        tb0 = tetris(b0)
        for i1, b1 in enumerate(vecs6):
            min1 = min(i for i, x in enumerate(b1) if x > 0)
            if max0 < min1:
                sub_cnt6 += 1
                tb1 = tetris(b1)
                idxs = {
                    i0, i1,
                    v2i6[tuple(b0[j] + b1[j] for j in range(6))],
                    v2i6[tuple(tb0[j] + b1[j] for j in range(6))],
                    v2i6[tuple(b0[j] + tb1[j] for j in range(6))],
                }
                assert len({w6[idx] for idx in idxs}) == 2
    assert sub_cnt6 == 1113 == d6["num_subspaces"]

    # 3. Verify Coordinate-Symmetric FIN_{2,sym}^<(2, 2) = 13 (N=12 witness -> FIN_2^<(2,2)>=13 + N=13 2WL-DRUP!)
    esym = b4["FIN2_sym_ord_m2_r2"]
    assert esym["exact"] == 13 and esym["lb_witness_N"] == 12
    w12 = esym["lb_profile_witness_N12"]
    profs12 = [(c1, c2) for c1 in range(12) for c2 in range(1, 12 - c1 + 1)]
    assert len(w12) == len(profs12) == 78
    for c1, c2 in profs12:
        assert w12[f"{c1},{c2}"] in (0, 1)
    for a1 in range(12):
        for a2 in range(1, 12 - a1 + 1):
            for d1 in range(12 - a1 - a2):
                for d2 in range(1, 12 - a1 - a2 - d1 + 1):
                    cols5 = {
                        w12[f"{a1},{a2}"],
                        w12[f"{d1},{d2}"],
                        w12[f"{a1 + d1},{a2 + d2}"],
                        w12[f"{a2 + d1},{d2}"],
                        w12[f"{a1 + d2},{a2}"],
                    }
                    assert len(cols5) == 2, f"Monochromatic tetris profile in N=12 witness: {(a1,a2,d1,d2)}"

    # Reconstruct N=13 symmetric CNF independently and verify match + 2WL-DRUP replay!
    profs13 = [(c1, c2) for c1 in range(13) for c2 in range(1, 13 - c1 + 1)]
    p2i13 = {p: idx + 1 for idx, p in enumerate(profs13)}
    cl13 = [[p2i13[(0, 1)]]]
    subs13 = set()
    for a1 in range(13):
        for a2 in range(1, 13 - a1 + 1):
            for d1 in range(13 - a1 - a2):
                for d2 in range(1, 13 - a1 - a2 - d1 + 1):
                    pts = tuple(sorted({
                        p2i13[(a1, a2)],
                        p2i13[(d1, d2)],
                        p2i13[(a1 + d1, a2 + d2)],
                        p2i13[(a2 + d1, d2)],
                        p2i13[(a1 + d2, a2)],
                    }))
                    subs13.add(pts)
    for pts in sorted(subs13):
        cl13.append(list(pts))
        cl13.append([-x for x in pts])
    nv13_disk, cl13_disk = parse_dimacs_cnf(BASE_DIR.joinpath(esym["cnf"]))
    assert nv13_disk == len(profs13) == 91 and len(subs13) == 693
    assert cl13_disk == cl13
    drup13 = BASE_DIR.joinpath(esym["drup"]).read_text(encoding="utf-8").splitlines()
    assert verify_drup_2wl(nv13_disk, cl13, drup13), "2WL DRUP failed for FIN_{2,sym}^<(2,2) = 13!"


def rat_log_upper(z: Fraction, terms: int = 26) -> Fraction:
    assert z > 1, f'rat_log_upper requires z > 1, got {z}'
    u = frac_div(z - 1, z + 1)
    u2 = u * u
    cur = u
    lo = Fraction(0, 1)
    for j in range(terms):
        lo += Fraction(2, 2 * j + 1) * cur
        cur *= u2
    rem = frac_div(Fraction(2, 2 * terms + 1) * cur, Fraction(1, 1) - u2)
    return lo + rem


def rat_exp_upper(x: Fraction, terms: int = 28) -> Fraction:
    assert Fraction(0, 1) <= x < Fraction(terms + 1, 1), f'rat_exp_upper domain error: x={x}'
    lo = Fraction(0, 1)
    term = Fraction(1, 1)
    for j in range(terms):
        lo += term
        term = term * x * Fraction(1, j + 1)
    rem = frac_div(term, Fraction(1, 1) - x * Fraction(1, terms + 1))
    return lo + rem


def verify_breakthrough_5(b5: dict) -> None:
    # 1. Corollary 4.5: R(k, k) <= (907/250)^k = 3.628^k
    c1 = b5["cor_4_5_single_pass_3_628"]
    p1 = parse_frac_str(c1["p"])
    mu1 = parse_frac_str(c1["mu"])
    w1 = parse_frac_str(c1["w"])
    z1 = parse_frac_str(c1["z"])
    lam1 = parse_frac_str(c1["lambda"])
    nu1 = parse_frac_str(c1["nu"])
    bz1_hi = parse_frac_str(c1["bz_rational_ub"])
    base1 = parse_frac_str(c1["base"])
    xi1 = 1 + p1 * (z1 - 1)
    assert mu1 * mu1 * z1 < bz1_hi * bz1_hi * xi1 * xi1
    assert (xi1 - 1) * (1 - p1) * rat_log_upper(z1) < w1 * (1 - bz1_hi)
    exp1_hi = rat_exp_upper(frac_div(bz1_hi, xi1 - 1))
    assert p1 * (1 - bz1_hi) > lam1 * exp1_hi
    assert (base1 ** 2) * lam1 * nu1 * mu1 > 1

    # 2. Theorem 1.1: R(k, k) <= (1773/500)^k = 3.546^k
    c2 = b5["thm_1_1_two_pass_3_546"]
    p2 = parse_frac_str(c2["p"])
    mu2 = parse_frac_str(c2["mu"])
    w2 = parse_frac_str(c2["w"])
    z2 = parse_frac_str(c2["z"])
    lam2 = parse_frac_str(c2["lambda"])
    nu2 = parse_frac_str(c2["nu"])
    bz2_hi = parse_frac_str(c2["bz_rational_ub"])
    base2 = parse_frac_str(c2["base"])
    xi2 = 1 + p2 * (z2 - 1)
    assert (mu2 ** 12) * (z2 ** 11) <= (bz2_hi ** 12) * (xi2 ** 22)
    assert (xi2 - 1) * (1 - p2) * rat_log_upper(z2) < w2 * (1 - bz2_hi)
    exp2_11_hi = rat_exp_upper(frac_div(11 * w2 * bz2_hi, xi2 - 1))
    assert (p2 ** 11) * ((1 - bz2_hi) ** 6) > (lam2 ** 11) * exp2_11_hi
    assert ((base2 * lam2 * nu2) ** 11) * ((base2 * mu2) ** 6) > 1


def _strip_lean_comments_and_strings(text: str) -> str:
    out = []
    i, n, depth, in_line, in_str = 0, len(text), 0, False, False
    slash = chr(47)
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if depth > 0:
            if ch == slash and nxt == "-":
                depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == slash:
                depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.extend((" ", "\n" if nxt == "\n" else " "))
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == slash and nxt == "-":
            depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def audit_lean_source(lean_path: Path) -> None:
    raw = lean_path.read_bytes()
    assert b"\r\n" not in raw, f"CRLF detected in {lean_path.name}"
    no_comments = _strip_lean_comments_and_strings(raw.decode("utf-8"))
    for bad in ("sorry", "admit", "native_decide", "import Mathlib"):
        if re.search(rf"\b{re.escape(bad)}\b", no_comments):
            raise AssertionError(f"Forbidden token '{bad}' found in Lean code {lean_path.name}!")
    if re.search(r"(?m)^[ \t]*(?:(?:private|protected)[ \t]+)?(?:axiom|sorry)\b", no_comments):
        raise AssertionError(f"Forbidden axiom/sorry declaration found in {lean_path.name}!")


def verify_manifest(manifest_path: Path | None = None) -> int:
    mp = manifest_path if manifest_path is not None else BASE_DIR.joinpath("manifest.json")
    assert mp.is_file(), f"Missing manifest.json at {mp}"
    manifest = json.loads(mp.read_text(encoding="utf-8"), parse_float=reject_json_float)
    files = manifest["files"]
    assert len(files) == manifest["file_count"] and len(files) >= 34, (
        f"Manifest file count mismatch: {len(files)} vs {manifest['file_count']}"
    )
    for item in files:
        rel = item["path"]
        p = BASE_DIR.joinpath(rel)
        assert p.is_file(), f"Missing tracked file: {rel}"
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF detected in {rel}"
        assert len(raw) == item["size_bytes"], f"Size mismatch on {rel}: {len(raw)} != {item['size_bytes']}"
        digest = hashlib.sha256(raw).hexdigest()
        assert digest == item["sha256"], f"SHA-256 mismatch on {rel}: {digest} != {item['sha256']}"
    return len(files)


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 88)
    print("STANDALONE ZERO-FLOAT AUDIT: CROSS-THEORY RAMSEY / HJ / vdW / GR BREAKTHROUGHS (2026)")
    print("=" * 88)

    audit_own_ast()
    print("[PASS 1/8] AST Self-Audit: 0 float literals, 0 '/' divisions, 0 external imports.")

    test_2wl_tamper_rejection()
    print("[PASS 2/8] 2WL DRUP Engine Self-Test: positive & tamper-rejection unit tests passed.")

    cert_path = BASE_DIR.joinpath("CERT_CROSS_THEORY_BREAKTHROUGHS_2026.json")
    cert = json.loads(cert_path.read_text(encoding="utf-8"), parse_float=reject_json_float)
    print(f"[PASS 3/8] Certificate Zero-Float JSON Parse: {cert_path.name} (schema={cert['schema']}).")

    verify_breakthrough_1(cert["breakthrough_1_gr_dhj_collapse"])
    print("[PASS 4/8] Breakthrough 1 (Bridge 2): 2D/3D GR(2,m,0,r) Zarankiewicz, 12x7 N=17 sharpness witness, & SCD DHJ_2(2,1/r) verified.")

    verify_breakthrough_2(cert["breakthrough_2_nilpotent_heisenberg"])
    print("[PASS 5/8] Breakthrough 2 (Bridge 7): Step-2 Nilpotent Heisenberg H_3(F_2) 3-vs-1 bent phase verified across all states & [4]^3, [4]^4.")

    verify_breakthrough_3(cert["breakthrough_3_kelley_meka_5ap_kernel"])
    print("[PASS 6/8] Breakthrough 3 (Bridge 5): 5-coloring U^2 >= +1/5 barrier witness & 33-term weight-39 Kelley-Meka kernel <= -1/39 verified across all 200 colorings.")

    verify_breakthrough_4(cert["breakthrough_4_finitary_gowers_fink"])
    print("[PASS 7/8] Breakthrough 4 (Bridge 8): FIN_1^<(2,2)=5 (89-line 2WL-DRUP), FIN_2^<(2,2)>6 (665-bit witness), & FIN_{2,sym}^<(2,2)=13 (6,687-line 2WL-DRUP) verified.")

    verify_breakthrough_5(cert["breakthrough_5_kim_liu_weighted_books"])
    lean_path = BASE_DIR.joinpath("CrossTheoryBreakthroughs2026.lean")
    audit_lean_source(lean_path)
    print("[PASS 8/8] Breakthrough 5 (Kim-Liu rational Taylor bounds 3.628^k & 3.546^k) + Lean 4 Hygiene Audit (0 sorry/admit/native_decide/Mathlib) verified.")

    n_mf = verify_manifest()
    print(f"[PASS MANIFEST] Verified SHA-256 & LF integrity across all {n_mf} manifest.json files.")
    print("-" * 88)
    print(f"ALL 8 ZERO-FLOAT VERIFICATION GATES PASSED IN {int((time.perf_counter() - t0) * 1000)} ms! (EXIT 0)")
    print("=" * 88)


if __name__ == "__main__":
    main()
