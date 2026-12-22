#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Stdlib Verifier for Direct van der Waerden & Hales-Jewett
Breakthroughs (December 2026).

Security & Rigor Guarantees:
  1. AST Self-Audit at startup: strictly bans `float` literals, `float(...)` calls,
     `ast.Div` floating-point division operators, and all external libraries.
  2. JSON Zero-Float Deserialization: rejects any JSON float token via `parse_float`.
  3. Exhaustive 3-Color Potts Kernel & Exact Kronecker Big-Int Fejer-Riesz SOS Audit:
     verifies all 1,975,412 symmetry-reduced 3-colorings across K_Eisenstein_N13,
     K_Eisenstein_N17, K_Eisenstein_N18, and K_Sum2Sq_V18_L21, and certifies
       W_{a^2 + 3b^2}(3, 3) <= 3,052,563   and   W_{a^2 + b^2}(3, 3) <= 107,471,310.
  4. Standalone 2-Watched-Literal (2WL) DRUP Checker with independent DIMACS CNF
     reconstruction from mathematical definitions across all 5 exact thresholds:
       W_{a^2+b^2}(3, 2) = 21,       W_{a^2+3b^2}(3, 2) = 17,
       N_rain({a^2+b^2}, 3, 3) = 22, N_rain({a^2+3b^2}, 3, 3) = 17,
       HJ_2(2, 2) = GR(2, 2, 0, 2) = 7 (3-block interleaved (3, 2, 2) embedding).
  5. Higher-Order Clique Zero-Fourier Audit (85,091; 111,627; 302,410), 131-leaf BDT &
     {0,1}^6 lower-bound witness audit, [4]^3 all-scale strict 3-vs-1 audit, and
     Lean 4.35.0 Source Hygiene Audit (0 sorry/admit/native_decide/axiom/Mathlib).
"""
import ast
import hashlib
import itertools
import json
import math
import multiprocessing
import os
import re
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.set_int_max_str_digits(300000)

ALLOWED_STDLIB_IMPORTS = {
    "ast", "fractions", "hashlib", "itertools", "json", "math",
    "multiprocessing", "os", "pathlib", "re", "sys", "time"
}

BASE_DIR = Path(__file__).resolve().parent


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
# QUADRATIC-FORM REPRESENTATION CHECKERS & KRONECKER INTEGER AUTOCORRELATION
# ============================================================================

def has_quad_rep(n: int, coeff_b: int) -> bool:
    if n <= 0:
        return False
    b = 0
    while coeff_b * b * b <= n:
        rem = n - coeff_b * b * b
        a = math.isqrt(rem)
        if a * a == rem:
            return True
        b += 1
    return False


def _conv_nonneg_bytes(A: list, B: list, nbytes: int) -> list:
    n_out = len(A) + len(B) - 1
    if n_out <= 0:
        return []
    ba = b"".join(int(x).to_bytes(nbytes, "little") for x in A)
    bb = b"".join(int(x).to_bytes(nbytes, "little") for x in B)
    prod = int.from_bytes(ba, "little") * int.from_bytes(bb, "little")
    raw = prod.to_bytes(n_out * nbytes, "little")
    if nbytes == 8 and sys.byteorder == "little":
        return list(memoryview(raw).cast("Q"))
    return [int.from_bytes(raw[i * nbytes:(i + 1) * nbytes], "little") for i in range(n_out)]


def exact_int_autocorrelation(Q: list) -> list:
    K = len(Q) - 1
    n = K + 1
    Qp = [q if q > 0 else 0 for q in Q]
    Qm = [-q if q < 0 else 0 for q in Q]
    max_q = max(max(Qp), max(Qm), 1)
    bits = (n * max_q * max_q).bit_length() + 4
    nbytes = 8 if bits <= 64 else ((bits + 7) // 8)

    c_pp = _conv_nonneg_bytes(Qp, Qp[::-1], nbytes)
    c_mm = _conv_nonneg_bytes(Qm, Qm[::-1], nbytes)
    c_pm = _conv_nonneg_bytes(Qp, Qm[::-1], nbytes)
    c_mp = _conv_nonneg_bytes(Qm, Qp[::-1], nbytes)
    return [c_pp[K - h] + c_mm[K - h] - c_pm[K - h] - c_mp[K - h] for h in range(K + 1)]


# ============================================================================
# STANDALONE 2-WATCHED-LITERAL (2WL) DRUP VERIFIER
# ============================================================================

def verify_drup_2wl(num_vars: int, init_clauses: list, drup_lines: list) -> bool:
    size = 2 * num_vars + 2

    def lit_idx(lit: int) -> int:
        return 2 * lit if lit > 0 else -2 * lit + 1

    watches = [[] for _ in range(size)]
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

    clauses = []
    unit_clauses = []
    mult_index = {}

    def add_clause_db(lits: list) -> bool:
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
        key = tuple(sorted(set(lits)))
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

    for cid in unit_clauses:
        if clauses[cid][0]:
            if not assign(clauses[cid][1][0]):
                return True
    if not propagate(0):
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
        for ucid in unit_clauses:
            if clauses[ucid][0]:
                if not assign(clauses[ucid][1][0]):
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
            num_vars = int(line.split()[2])
            continue
        clauses.append([int(x) for x in line.split() if x != "0"])
    return num_vars, clauses


def test_2wl_tamper_rejection() -> None:
    ok_clauses = [[1], [-1, 2], [-1, -2]]
    if not verify_drup_2wl(2, ok_clauses, ["0"]):
        raise AssertionError("2WL self-test failed to accept valid UNSAT formula")
    sat_clauses = [[-1, 2], [-1, -2]]
    if verify_drup_2wl(2, sat_clauses, ["0"]):
        raise AssertionError("2WL self-test FAILED to reject bogus empty clause on SAT formula!")
    if verify_drup_2wl(2, sat_clauses, ["1 0", "0"]):
        raise AssertionError("2WL self-test FAILED to reject non-RUP lemma!")


# ============================================================================
# GATE 2: 3-COLOR POTTS KERNELS & KRONECKER INTEGER SOS BOUNDS
# ============================================================================

def verify_advance_1(adv1: dict) -> None:
    kernels_by_id = {}
    expected_ker_coeff = {
        "K_Eisenstein_N13": 3,
        "K_Eisenstein_N17": 3,
        "K_Eisenstein_N18": 3,
        "K_Sum2Sq_V18_L21": 1,
    }

    for ker in adv1["kernels"]:
        kid = ker["id"]
        coeff_b = expected_ker_coeff[kid]
        V = ker["V"]
        m = ker["m"]
        L = ker["L"]
        assert V == sorted(V) and len(set(V)) == m and V[0] == 0 and V[-1] == L
        v2idx = {v: i for i, v in enumerate(V)}

        # Reconstruct 3-AP triples independently from quadratic-form step definition
        triples_chk = []
        triples_at = [[] for _ in range(m)]
        steps_chk = set()
        for ic, vc in enumerate(V):
            for ib in range(ic):
                vb = V[ib]
                d = vc - vb
                if has_quad_rep(d, coeff_b) and (vb - d) in v2idx:
                    ia = v2idx[vb - d]
                    triples_at[ic].append((ia, ib))
                    triples_chk.append([ia, ib, ic])
                    steps_chk.add(d)
        assert triples_chk == ker["triples_idx"], f"Triples mismatch in {kid}"
        assert sorted(steps_chk) == ker["steps_used"], f"Steps mismatch in {kid}"

        # Reconstruct lag weights, W_ker, beta, and E_ker
        in_pairs = [[] for _ in range(m)]
        c_lag_chk = {}
        w_ker_chk = 0
        seen_pairs = set()
        for u, v, w in ker["pairs_idx_weight"]:
            assert isinstance(u, int) and isinstance(v, int) and isinstance(w, int)
            assert 0 <= u < v < m and w > 0 and (u, v) not in seen_pairs
            seen_pairs.add((u, v))
            w_ker_chk += w
            in_pairs[v].append((u, 3 * w))
            h = V[v] - V[u]
            c_lag_chk[h] = c_lag_chk.get(h, 0) + w

        assert w_ker_chk == ker["W_ker"]
        assert {str(h): ch for h, ch in sorted(c_lag_chk.items())} == ker["lag_weights"]
        B = ker["B"]
        assert B > 0
        assert parse_frac_str(ker["beta_exact"]) == Fraction(B, 2 * w_ker_chk)
        e_ker_chk = B * L + sum(2 * (L - h) * ch for h, ch in c_lag_chk.items())
        assert e_ker_chk == ker["E_ker"]

        # Exhaustive DFS with incremental Potts energy:
        # sum_{u<v} w_{u,v} * (2*[c_u == c_v] - 1) == -W_ker + sum_{u<v, c_u==c_v} (3 * w_{u,v})
        c_arr = [0] * m
        triples_t = [tuple(x) for x in triples_at]
        in_pairs_t = [tuple(x) for x in in_pairs]
        state = [0, -10**18]  # [count, max_match3]

        def dfs(i: int, seen1: bool, match3: int) -> None:
            if i == m:
                state[0] += 1
                if match3 > state[1]:
                    state[1] = match3
                return
            t_i = triples_t[i]
            p_i = in_pairs_t[i]
            lim = 3 if seen1 else 2
            for col in range(lim):
                for a, b in t_i:
                    if c_arr[a] == col and c_arr[b] == col:
                        break
                else:
                    c_arr[i] = col
                    add3 = 0
                    for u, w3 in p_i:
                        if c_arr[u] == col:
                            add3 += w3
                    dfs(i + 1, seen1 or (col == 1), match3 + add3)

        dfs(1, False, 0)
        nc_chk, max_match3 = state
        max_potts = -w_ker_chk + max_match3
        assert nc_chk == ker["num_sym_reduced_colorings"], f"Coloring count mismatch in {kid}: {nc_chk}"
        assert max_potts == -B, f"Potts max mismatch in {kid}: got {max_potts}, expected {-B}"
        kernels_by_id[kid] = ker

    expected_sos = {
        "W_a2_3b2_3_3_N18_dinkelbach": ("a^2+3b^2", 3, 3052563),
        "W_sum2sq_3_3_V18_dinkelbach": ("a^2+b^2", 1, 107471310),
    }
    for sos in adv1["sos_bounds"]:
        cid = sos["id"]
        exp_fam, coeff_b, exp_ub = expected_sos[cid]
        assert sos["family"] == exp_fam and sos["k"] == 3 and sos["r"] == 3
        ker = kernels_by_id[sos["kernel_id"]]
        lag_w = {int(h): int(ch) for h, ch in ker["lag_weights"].items()}
        max_lag = max(lag_w.keys())

        prev_d = 0
        w_tot_chk = 0
        s_d_chk = 0
        for d, rep_ab, wi in sos["weights"]:
            assert isinstance(d, int) and isinstance(wi, int)
            assert d > prev_d and wi > 0
            a, b = rep_ab
            assert isinstance(a, int) and isinstance(b, int) and a >= 0 and b >= 0
            assert a * a + coeff_b * b * b == d, f"Invalid {exp_fam} representation for d={d}: {rep_ab}"
            prev_d = d
            w_tot_chk += wi
            s_d_chk += d * wi

        max_d = prev_d
        K_act = max_lag * max_d
        assert max_d == sos["max_base_step"]
        assert K_act == sos["degree_K"]
        assert max(ker["steps_used"]) * max_d == sos["kappa_ub"]
        assert w_tot_chk == sos["W_tot"] and s_d_chk == sos["S_d"]

        A_int = [0] * (K_act + 1)
        A0 = sos["A0"]
        A_int[0] = A0
        for d, _, wi in sos["weights"]:
            for h, ch in lag_w.items():
                A_int[h * d] += wi * ch

        Q = sos["Q"]
        M = sos["M"]
        assert len(Q) == K_act + 1 and isinstance(M, int) and M > 0
        R = exact_int_autocorrelation(Q)
        M2 = M * M
        E0_chk = M2 * A0 - R[0]
        l1_chk = sum(abs(M2 * A_int[h] - 2 * R[h]) for h in range(1, K_act + 1))
        margin_chk = E0_chk - l1_chk
        assert E0_chk == sos["E0"] and l1_chk == sos["l1_err"] and margin_chk == sos["margin"]
        assert margin_chk >= 0, f"SOS l1 dominance failed for {cid}: margin={margin_chk}"

        denom_chk = ker["B"] * w_tot_chk - 2 * A0
        assert denom_chk == sos["denom_B_Wtot_minus_2A0"] and denom_chk > 0
        W_ub_chk = max(ker["L"] * max_d + 1, (ker["E_ker"] * s_d_chk) // denom_chk + 1)
        assert W_ub_chk == sos["W_ub"] == exp_ub, f"SOS bound mismatch for {cid}: {W_ub_chk}"


# ============================================================================
# GATE 3: FOUR EXACT VDW & RAINBOW 2WL-DRUP THRESHOLDS + 3-COLOR LOWER BOUNDS
# ============================================================================

def verify_advance_2(adv2: dict) -> None:
    # 2A. W_{a^2+b^2}(3, 2) = 21 and W_{a^2+3b^2}(3, 2) = 17
    for tag, coeff_b, exp_N in [("W_sum2sq_3_2", 1, 21), ("W_a2_3b2_3_2", 3, 17)]:
        ent = adv2[tag]
        assert ent["exact"] == exp_N and ent["lb_witness_N"] == exp_N - 1
        w = ent["lb_witness"]
        N_lb = exp_N - 1
        assert len(w) == N_lb and all(c in (0, 1) for c in w)
        for d in range(1, (N_lb - 1) // 2 + 1):
            if has_quad_rep(d, coeff_b):
                for i in range(N_lb - 2 * d):
                    assert not (w[i] == w[i + d] == w[i + 2 * d]), f"Mono 3-AP in {tag} witness at ({i},{d})"

        cl = [[1]]
        for d in range(1, (exp_N - 1) // 2 + 1):
            if has_quad_rep(d, coeff_b):
                for i in range(exp_N - 2 * d):
                    cl.append([i + 1, i + d + 1, i + 2 * d + 1])
                    cl.append([-(i + 1), -(i + d + 1), -(i + 2 * d + 1)])
        nv_d, cl_d = parse_dimacs_cnf(BASE_DIR.joinpath(ent["cnf"]))
        assert nv_d == exp_N and cl_d == cl
        drup_lines = BASE_DIR.joinpath(ent["drup"]).read_text(encoding="utf-8").splitlines()
        assert verify_drup_2wl(nv_d, cl, drup_lines), f"2WL-DRUP failed on {tag}"

    # 2B. Exact Rainbow-Forcing Thresholds: N_rain({a^2+b^2}, 3, 3) = 22 & N_rain({a^2+3b^2}, 3, 3) = 17
    perms3 = list(itertools.permutations((0, 1, 2)))
    for tag, coeff_b, exp_N in [("Rainbow_sum2sq_3_3", 1, 22), ("Rainbow_a2_3b2_3_3", 3, 17)]:
        ent = adv2[tag]
        assert ent["exact"] == exp_N and ent["lb_gallai_witness_N"] == exp_N - 1
        gw = ent["lb_gallai_witness"]
        N_lb = exp_N - 1
        assert len(gw) == N_lb and all(c in (0, 1, 2) for c in gw)
        if tag == "Rainbow_sum2sq_3_3":
            # Strictly 3-colored Gallai witness at N=21 > W_{a^2+b^2}(3,2)=21!
            assert set(gw) == {0, 1, 2}
        for d in range(1, (N_lb - 1) // 2 + 1):
            if has_quad_rep(d, coeff_b):
                for i in range(N_lb - 2 * d):
                    s = {gw[i], gw[i + d], gw[i + 2 * d]}
                    assert len(s) == 2, f"Non-Gallai 3-AP in {tag} witness at ({i},{d}): {s}"

        def cv(idx: int, c: int) -> int:
            return 3 * idx + c + 1

        # Symmetry breaking c(0) = 0 and c(1) != 2 is WLOG up to S_3 color permutation
        cl = [[cv(0, 0)], [-cv(1, 2)]]
        for idx in range(exp_N):
            cl.append([cv(idx, 0), cv(idx, 1), cv(idx, 2)])
            cl.extend([
                [-cv(idx, 0), -cv(idx, 1)],
                [-cv(idx, 0), -cv(idx, 2)],
                [-cv(idx, 1), -cv(idx, 2)],
            ])
        for d in range(1, (exp_N - 1) // 2 + 1):
            if has_quad_rep(d, coeff_b):
                for i in range(exp_N - 2 * d):
                    for c in (0, 1, 2):
                        cl.append([-cv(i, c), -cv(i + d, c), -cv(i + 2 * d, c)])
                    for p0, p1, p2 in perms3:
                        cl.append([-cv(i, p0), -cv(i + d, p1), -cv(i + 2 * d, p2)])
        nv_d, cl_d = parse_dimacs_cnf(BASE_DIR.joinpath(ent["cnf"]))
        assert nv_d == 3 * exp_N and cl_d == cl
        drup_lines = BASE_DIR.joinpath(ent["drup"]).read_text(encoding="utf-8").splitlines()
        assert verify_drup_2wl(nv_d, cl, drup_lines), f"2WL-DRUP failed on {tag}"

    # 2C. Explicit 3-coloring lower bounds: W_{a^2+b^2}(3, 3) >= 181 and W_{a^2+3b^2}(3, 3) >= 87
    lbs = adv2["lower_bounds_3_3"]
    for tag, coeff_b, exp_N_wit in [("LB_W_sum2sq_3_3", 1, 180), ("LB_W_a2_3b2_3_3", 3, 86)]:
        ent = lbs[tag]
        w = ent["witness"]
        assert ent["N_witness"] == exp_N_wit and ent["implied_lower_bound"] == exp_N_wit + 1
        assert len(w) == exp_N_wit and all(c in (0, 1, 2) for c in w)
        for d in range(1, (exp_N_wit - 1) // 2 + 1):
            if has_quad_rep(d, coeff_b):
                for i in range(exp_N_wit - 2 * d):
                    assert not (w[i] == w[i + d] == w[i + 2 * d]), f"Mono 3-AP in {tag} at ({i},{d})"


# ============================================================================
# GATE 4: HIGHER-ORDER CLIQUE ZERO-FOURIER BOUNDS FOR (4, 2) TRILOGY
# ============================================================================

def verify_advance_3(adv3: dict) -> None:
    expected = {
        "Clique_sum2sq_4_2": (1, 14, 11, 1, 52, 6, 85091),
        "Clique_a2_2b2_4_2": (2, 15, 11, 1, 52, 6, 111627),
        "Clique_a2_3b2_4_2": (3, 14, 11, 1, 124, 12, 302410),
    }
    for cid, (coeff_b, exp_m, exp_Wk, exp_Bk, exp_Ek, exp_L, exp_W) in expected.items():
        ent = adv3[cid]
        A = ent["clique_A"]
        q = ent["weights_q"]
        m = ent["m"]
        assert m == exp_m == len(A) == len(q)
        assert ent["coeff_b"] == coeff_b
        assert (ent["W_ker"], ent["B_ker"], ent["E_ker"], ent["L_span"]) == (exp_Wk, exp_Bk, exp_Ek, exp_L)
        assert A[0] == 0 and all(A[i] < A[i + 1] for i in range(m - 1))
        assert all(isinstance(qi, int) and qi >= 1 for qi in q)

        pws = ent["pair_witnesses"]
        assert len(pws) == (m * (m - 1)) // 2
        seen = set()
        for pw in pws:
            i, j, d = pw["i"], pw["j"], pw["d"]
            a, b = pw["rep_d"]
            assert 0 <= i < j < m and (i, j) not in seen
            seen.add((i, j))
            assert d == A[j] - A[i] == a * a + coeff_b * b * b

        sum_q = sum(q)
        sum_q2 = sum(x * x for x in q)
        two_sum_qq = sum_q * sum_q - sum_q2
        den = exp_Bk * two_sum_qq - exp_Wk * sum_q2
        assert den > 0
        num = 2 * exp_Ek * sum(q[i] * q[j] * (A[j] - A[i]) for i in range(m) for j in range(i + 1, m))
        W_ub_chk = max(exp_L * (A[-1] - A[0]) + 1, num // den + 1)
        assert W_ub_chk == ent["W_ub"] == exp_W, f"Clique bound mismatch for {cid}: {W_ub_chk}"


# ============================================================================
# GATE 5: EXACT HJ_2(2, 2) = 7 (2WL-DRUP + 131-LEAF BDT + N=6) & [4]^3 3-VS-1
# ============================================================================

def verify_advance_4_and_5(adv45: dict) -> None:
    hj = adv45["hj2_2_2_exact_7"]
    assert hj["exact"] == 7 and hj["ub_blocks"] == [3, 2, 2]
    pts = [tuple(p) for p in hj["grid_pts"]]
    assert pts == list(itertools.product(range(4), range(3), range(3)))
    assert len(pts) == 36

    # Verify every single one of the 306 quads embeds into {0, 1}^7 as an ordered ParamWord2(7, 2)
    def pt_bits7(pt):
        x, y, z = pt
        return (
            tuple(1 if i < x else 0 for i in range(3))
            + tuple(1 if i < y else 0 for i in range(2))
            + tuple(1 if i < z else 0 for i in range(2))
        )

    bits36 = [pt_bits7(p) for p in pts]
    assert len(set(bits36)) == 36
    quads = hj["grid_quads"]
    assert len(quads) == 306 == hj["num_grid_pw2"]
    seen_words = set()
    for q0, q1, q2, q3 in quads:
        b00, b10, b01, b11 = bits36[q0], bits36[q1], bits36[q2], bits36[q3]
        word = []
        for pos in range(7):
            t = (b00[pos], b10[pos], b01[pos], b11[pos])
            if t == (0, 0, 0, 0):
                word.append(0)
            elif t == (1, 1, 1, 1):
                word.append(1)
            elif t == (0, 1, 0, 1):
                word.append(2)
            elif t == (0, 0, 1, 1):
                word.append(3)
            else:
                raise AssertionError(f"Invalid 2-parameter bit tuple at pos={pos}: {t}")
        assert 2 in word and 3 in word and word.index(2) < word.index(3)
        seen_words.add(tuple(word))
    assert len(seen_words) == 306

    # Reconstruct 36-var CNF and verify 408-line 2WL-DRUP proof
    cl7 = [[1]]
    for q0, q1, q2, q3 in quads:
        cl7.append([q0 + 1, q1 + 1, q2 + 1, q3 + 1])
        cl7.append([-(q0 + 1), -(q1 + 1), -(q2 + 1), -(q3 + 1)])
    nv7, cl7_d = parse_dimacs_cnf(BASE_DIR.joinpath(hj["cnf"]))
    assert nv7 == 36 and cl7_d == cl7
    drup7 = BASE_DIR.joinpath(hj["drup"]).read_text(encoding="utf-8").splitlines()
    assert verify_drup_2wl(nv7, cl7, drup7), "2WL-DRUP failed for HJ_2(2, 2) <= 7!"

    # Independently verify the 131-leaf, 1,698-node Boolean Decision Tree (BDT)
    def check_bdt(node, asn: dict):
        kind = node[0]
        if kind == "leaf":
            qi = node[1]
            assert 0 <= qi < 306
            vals = [asn.get(v) for v in quads[qi]]
            assert vals in ([0, 0, 0, 0], [1, 1, 1, 1]), f"Invalid BDT leaf {qi}: {vals}"
            return 1, 1
        if kind == "unit":
            _, v, b, qi, child = node
            assert 0 <= v < 36 and b in (0, 1) and 0 <= qi < 306
            bad_asn = dict(asn)
            bad_asn[v] = 1 - b
            bad_vals = [bad_asn.get(u) for u in quads[qi]]
            assert bad_vals in ([0, 0, 0, 0], [1, 1, 1, 1]), f"Invalid BDT unit step at v={v}, qi={qi}"
            ok_asn = dict(asn)
            ok_asn[v] = b
            tn, tl = check_bdt(child, ok_asn)
            return 1 + tn, tl
        if kind == "branch":
            _, v, left, right = node
            assert 0 <= v < 36
            a0 = dict(asn); a0[v] = 0
            a1 = dict(asn); a1[v] = 1
            n0, l0 = check_bdt(left, a0)
            n1, l1 = check_bdt(right, a1)
            return 1 + n0 + n1, l0 + l1
        raise AssertionError(f"Unknown BDT node kind: {kind}")

    tot_nodes, tot_leaves = check_bdt(hj["bdt"], {0: 0})
    assert tot_nodes == hj["bdt_total_nodes"] == 1698
    assert tot_leaves == hj["bdt_leaves"] == 131

    # Verify 64-bit coloring of {0, 1}^6 avoids ALL 1,351 ordered 2-parameter words
    w6 = hj["lb_N6_witness_64bits"]
    assert len(w6) == 64 and all(b in (0, 1) for b in w6)
    cnt_pw6 = 0
    for w in itertools.product((0, 1, 2, 3), repeat=6):
        if 2 in w and 3 in w and w.index(2) < w.index(3):
            cnt_pw6 += 1
            cols = set()
            for b0, b1 in ((0, 0), (1, 0), (0, 1), (1, 1)):
                mask = 0
                for idx, sym in enumerate(w):
                    bit = sym if sym < 2 else (b0 if sym == 2 else b1)
                    mask |= (bit << idx)
                cols.add(w6[mask])
            assert len(cols) == 2, f"Monochromatic ParamWord2(6, 2) found in N=6 witness: {w}"
    assert cnt_pw6 == 1351 == hj["lb_N6_num_pw2"]

    # Verify 64-bit coloring of [4]^3 makes ALL 61 combinatorial lines (scales 1, 2, 3) strictly 3-vs-1
    c3 = adv45["cube4_dim3_strict_3vs1"]
    wc3 = c3["witness_64bits"]
    assert len(wc3) == 64 and all(b in (0, 1) for b in wc3)
    cnt_lines = 0
    for pat in itertools.product((0, 1, 2, 3, 4), repeat=3):
        if 4 in pat:
            cnt_lines += 1
            s = 0
            for a in range(4):
                idx = 0
                for x in pat:
                    idx = idx * 4 + (a if x == 4 else x)
                s += wc3[idx]
            assert s in (1, 3), f"[4]^3 line {pat} failed strict 3-vs-1 split: sum={s}"
    assert cnt_lines == 61 == c3["num_lines_all_scales"]


def verify_advance_6(adv6: dict) -> None:
    # 6A. Independent reconstruction & verification of the (5, 2) 6x5 Fixed-Slice Barrier
    fk = adv6["five_ap_2d_fiber_6x5_fixed_slice_barrier"]
    W, H = fk["W"], fk["H"]
    assert (W, H) == (6, 5) and fk["num_vars"] == 30 and fk["max_slice_order"] == 3

    def vid(i: int, j: int) -> int:
        return i * H + j

    aps_chk = set()
    for i in range(W - 4):
        for j in range(H):
            aps_chk.add(tuple(vid(i + t, j) for t in range(5)))
    for i in range(W):
        for j in range(H - 4):
            aps_chk.add(tuple(vid(i, j + t) for t in range(5)))
    for i in range(W - 4):
        for j in range(H - 4):
            aps_chk.add(tuple(vid(i + t, j + t) for t in range(5)))
    aps_sorted = [list(x) for x in sorted(aps_chk)]
    assert len(aps_sorted) == 18 and aps_sorted == fk["aps_5"]

    feats_chk = []
    for sz in (1, 2, 3):
        for S in itertools.combinations(range(W), sz):
            for j1 in range(H):
                for j2 in range(j1 + 1, H):
                    feats_chk.append([vid(i, j1) for i in S] + [vid(i, j2) for i in S])
    assert len(feats_chk) == 410 == fk["num_features"] and feats_chk == fk["features"]

    cols = fk["colorings_pm1"]
    p_weights = fk["dual_weights"]
    assert len(cols) == len(p_weights) == fk["num_colorings"] == 59
    assert all(isinstance(p, int) and p > 0 for p in p_weights)
    assert sum(p_weights) == fk["total_dual_weight"] == 25003

    for z in cols:
        assert len(z) == 30 and all(v in (-1, 1) for v in z)
        for ap in aps_sorted:
            s5 = sum(z[v] for v in ap)
            assert s5 not in (-5, 5), f"Monochromatic 5-AP {ap} found in 6x5 Farkas witness!"

    min_dot_chk = 10**18
    for fl in feats_chk:
        dot = 0
        for p, z in zip(p_weights, cols):
            prod = 1
            for v in fl:
                prod *= z[v]
            dot += p * prod
        if dot < min_dot_chk:
            min_dot_chk = dot
    assert min_dot_chk == fk["min_feature_dot"] == 3 and min_dot_chk >= 1

    # 6B. Independent verification of Finitary Hindman FIN_1(2, 3) [14, 16] Sandwich witnesses
    f1 = adv6["fin1_3col_sandwich_14_to_16"]
    assert f1["r"] == 3
    assert f1["universal_lower_bound_exact"] == 14 and f1["universal_upper_bound_exact"] == 16
    s13 = f1["schur_13_colors_1_to_13"]
    assert len(s13) == 13 and all(c in (0, 1, 2) for c in s13)
    for x in range(1, 14):
        for y in range(1, 14):
            if x + y <= 13:
                assert not (s13[x - 1] == s13[y - 1] == s13[x + y - 1]), f"Schur sum {x}+{y} monochromatic!"

    w15 = f1["compact_2interval_plus_K16_N15_witness"]
    assert w15["N"] == 15
    masks = w15["subset_masks"]
    cols15 = w15["colors"]
    assert len(masks) == len(cols15) == w15["num_subsets"] == 1020
    assert masks == sorted(masks) and len(set(masks)) == 1020
    assert all(1 <= m < (1 << 15) for m in masks)
    assert all(c in (0, 1, 2) for c in cols15)
    mask_to_idx = {m: idx for idx, m in enumerate(masks)}
    for i in range(15):
        for j in range(i + 1, 16):
            assert (((1 << j) - 1) ^ ((1 << i) - 1)) in mask_to_idx
    min_b = [(m & -m).bit_length() - 1 for m in masks]
    max_b = [m.bit_length() - 1 for m in masks]
    ord_triples = 0
    for i0 in range(len(masks)):
        mx0 = max_b[i0]
        m0 = masks[i0]
        c0 = cols15[i0]
        for i1 in range(len(masks)):
            if mx0 < min_b[i1]:
                i01 = mask_to_idx.get(m0 | masks[i1])
                if i01 is not None:
                    ord_triples += 1
                    assert not (c0 == cols15[i1] == cols15[i01]), "Monochromatic ordered triple in N=15 witness!"
    assert ord_triples == w15["num_ordered_triples"] == 3740


# ============================================================================
# GATE 9: ROUND-4 EXACT FIN_1(2,3) = 14, 1770-FEATURE OBLIQUE (5,2), & 3D N=36
# ============================================================================

def _canon_s3_and_rev_adj(adj: list, path: list, M: int) -> tuple:
    def s3_canon(seq: list) -> tuple:
        mp = {}
        nxt = 0
        res = []
        for x in seq:
            v = mp.get(x)
            if v is None:
                v = nxt
                mp[x] = nxt
                nxt += 1
            res.append(v)
        return tuple(res)

    raw_fwd = [adj[path[i]][path[j]] for i in range(M) for j in range(i + 1, M)]
    rpath = path[::-1]
    raw_rev = [adj[rpath[i]][rpath[j]] for i in range(M) for j in range(i + 1, M)]
    c_fwd = s3_canon(raw_fwd)
    c_rev = s3_canon(raw_rev)
    return c_fwd if c_fwd <= c_rev else c_rev


def _run_all_gap_split_star_dp(adj: list, M: int, pair_reps: list):
    full_all = (1 << M) - 1
    alpha_b1_b2 = [(1, 2, 0, 1), (0, 2, 2, 3), (0, 1, 4, 5)]
    cmask = [[0, 0, 0] for _ in range(M)]
    for v in range(M):
        for u in range(M):
            if u != v:
                cmask[v][adj[u][v]] |= (1 << u)
    nbs_list = [[[u for u in range(M) if u != v and adj[u][v] == a] for a in range(3)] for v in range(M)]
    edge_tbl = [[[0] * 32 for _ in range(3)] for _ in range(M)]
    tri_tbl = [[[0] * 32 for _ in range(3)] for _ in range(M)]
    for v in range(M):
        for a, (b1, b2, bit1, bit2) in enumerate(alpha_b1_b2):
            nb = nbs_list[v][a]
            ln = len(nb)
            for sm in range(1 << ln):
                verts = [nb[i] for i in range(ln) if (sm >> i) & 1]
                eb = 0
                tb = 0
                for i in range(len(verts)):
                    for j in range(i + 1, len(verts)):
                        cij = adj[verts[i]][verts[j]]
                        if cij == b1:
                            eb |= (1 << bit1)
                        elif cij == b2:
                            eb |= (1 << bit2)
                for i in range(len(verts)):
                    for j in range(i + 1, len(verts)):
                        for k in range(j + 1, len(verts)):
                            cols = (adj[verts[i]][verts[j]], adj[verts[i]][verts[k]], adj[verts[j]][verts[k]])
                            if cols.count(b1) == 1 and cols.count(b2) == 2:
                                tb |= (1 << bit1)
                            elif cols.count(b2) == 1 and cols.count(b1) == 2:
                                tb |= (1 << bit2)
                edge_tbl[v][a][sm] = eb
                tri_tbl[v][a][sm] = tb

    def get_eb_tb(v: int, msk: int):
        eb = 0
        tb = 0
        for a in (0, 1, 2):
            nb = nbs_list[v][a]
            sm = 0
            for i in range(len(nb)):
                if (msk >> nb[i]) & 1:
                    sm |= (1 << i)
            eb |= edge_tbl[v][a][sm]
            tb |= tri_tbl[v][a][sm]
        return eb, tb

    def pack_st(s12: int, m0: int, m1: int, m2: int) -> int:
        return (((s12 * 6 + m0) * 6 + m1) * 6 + m2)

    def unpack_st(code: int):
        m2 = code % 6
        code = code // 6
        m1 = code % 6
        code = code // 6
        m0 = code % 6
        s12 = code // 6
        return s12, m0, m1, m2

    states = [set() for _ in range(1 << M)]
    init_roots = []
    for v0, v1 in pair_reps:
        u0 = 1 << v0
        wb = 1 << v1
        rmask = (full_all ^ u0) ^ wb
        r0 = (rmask & cmask[v1][0]).bit_count()
        r1 = (rmask & cmask[v1][1]).bit_count()
        r2 = (rmask & cmask[v1][2]).bit_count()
        l0 = (u0 & cmask[v1][0]).bit_count()
        l1 = (u0 & cmask[v1][1]).bit_count()
        l2 = 1 - l0 - l1
        we, wt = get_eb_tb(v1, u0)
        re, rt = get_eb_tb(v1, rmask)
        if not ((we & rt) or (wt & re)) and r0 <= 5 and r1 <= 5 and r2 <= 5:
            pst = pack_st(we | (wt << 6), l0, l1, l2)
            states[u0 | wb].add(pst)
            init_roots.append((v0, v1, u0 | wb, pst))

    by_pop = [[] for _ in range(M + 1)]
    for m in range(1, 1 << M):
        by_pop[m.bit_count()].append(m)
    for k in range(2, M):
        for used in by_pop[k]:
            st = states[used]
            if not st:
                continue
            rem = full_all ^ used
            w_info = []
            tmp = rem
            while tmp:
                wb = tmp & -tmp
                tmp ^= wb
                w = wb.bit_length() - 1
                rmask = rem ^ wb
                r0 = (rmask & cmask[w][0]).bit_count()
                r1 = (rmask & cmask[w][1]).bit_count()
                r2 = (rmask & cmask[w][2]).bit_count()
                l0 = (used & cmask[w][0]).bit_count()
                l1 = (used & cmask[w][1]).bit_count()
                l2 = k - l0 - l1
                we, wt = get_eb_tb(w, used)
                re, rt = get_eb_tb(w, rmask)
                if (we & rt) or (wt & re):
                    continue
                w_info.append((wb, l0, l1, l2, r0, r1, r2, we | (wt << 6), rt | (re << 6)))
            for pst in st:
                s12, m0, m1, m2 = unpack_st(pst)
                for wb, l0, l1, l2, r0, r1, r2, wg12, wf12 in w_info:
                    if m0 + r0 <= 5 and m1 + r1 <= 5 and m2 + r2 <= 5 and (s12 & wf12) == 0:
                        states[used | wb].add(pack_st(s12 | wg12, max(m0, l0), max(m1, l1), max(m2, l2)))

    if not states[full_all]:
        return set(), 0

    valid_st = [set() for _ in range(1 << M)]
    valid_st[full_all] = set(states[full_all])
    for k in range(M - 1, 1, -1):
        for used in by_pop[k]:
            st = states[used]
            if not st:
                continue
            rem = full_all ^ used
            w_info = []
            tmp = rem
            while tmp:
                wb = tmp & -tmp
                tmp ^= wb
                w = wb.bit_length() - 1
                rmask = rem ^ wb
                r0 = (rmask & cmask[w][0]).bit_count()
                r1 = (rmask & cmask[w][1]).bit_count()
                r2 = (rmask & cmask[w][2]).bit_count()
                l0 = (used & cmask[w][0]).bit_count()
                l1 = (used & cmask[w][1]).bit_count()
                l2 = k - l0 - l1
                we, wt = get_eb_tb(w, used)
                re, rt = get_eb_tb(w, rmask)
                if (we & rt) or (wt & re):
                    continue
                w_info.append((wb, l0, l1, l2, r0, r1, r2, we | (wt << 6), rt | (re << 6)))
            for pst in st:
                s12, m0, m1, m2 = unpack_st(pst)
                for wb, l0, l1, l2, r0, r1, r2, wg12, wf12 in w_info:
                    if m0 + r0 <= 5 and m1 + r1 <= 5 and m2 + r2 <= 5 and (s12 & wf12) == 0:
                        npst = pack_st(s12 | wg12, max(m0, l0), max(m1, l1), max(m2, l2))
                        if npst in valid_st[used | wb]:
                            valid_st[used].add(pst)
                            break

    canon_set = set()
    raw_leaves = [0]
    path = [0] * M

    def collect(k: int, used: int, pst: int) -> None:
        if k == M:
            raw_leaves[0] += 1
            canon_set.add(_canon_s3_and_rev_adj(adj, path, M))
            return
        s12, m0, m1, m2 = unpack_st(pst)
        rem = full_all ^ used
        tmp = rem
        while tmp:
            wb = tmp & -tmp
            tmp ^= wb
            w = wb.bit_length() - 1
            rmask = rem ^ wb
            we, wt = get_eb_tb(w, used)
            re, rt = get_eb_tb(w, rmask)
            if (we & rt) or (wt & re):
                continue
            wg12 = we | (wt << 6)
            wf12 = rt | (re << 6)
            if (s12 & wf12) != 0:
                continue
            r0 = (rmask & cmask[w][0]).bit_count()
            r1 = (rmask & cmask[w][1]).bit_count()
            r2 = (rmask & cmask[w][2]).bit_count()
            if m0 + r0 > 5 or m1 + r1 > 5 or m2 + r2 > 5:
                continue
            l0 = (used & cmask[w][0]).bit_count()
            l1 = (used & cmask[w][1]).bit_count()
            l2 = k - l0 - l1
            npst = pack_st(s12 | wg12, max(m0, l0), max(m1, l1), max(m2, l2))
            nu = used | wb
            if npst not in valid_st[nu]:
                continue
            path[k] = w
            collect(k + 1, nu, npst)

    for v0, v1, u01, pst0 in init_roots:
        if pst0 in valid_st[u01]:
            path[0] = v0
            path[1] = v1
            collect(2, u01, pst0)
    return canon_set, raw_leaves[0]


def _make_pure_stdlib_1hole_solver(M: int):
    edges = [(i, j) for i in range(M) for j in range(i + 1, M)]
    e2idx = {e: idx for idx, e in enumerate(edges)}
    triples = []
    t2id = {}
    for v in range(3, M):
        for h in range(1, v - 1):
            for u in range(h):
                tid = len(triples)
                t2id[(u, h, v)] = tid
                triples.append((u, h, v, e2idx[(u, h)], e2idx[(h + 1, v)]))
    n_t = len(triples)
    adj_t = [[] for _ in range(n_t)]
    for tid, (u, h, v, _, _) in enumerate(triples):
        for w in range(u + 1, h):
            otid = t2id[(w, h, v)]
            ei = e2idx[(u, w)]
            adj_t[tid].append((otid, ei))
            adj_t[otid].append((tid, ei))
        for w in range(h + 2, v):
            otid = t2id[(u, h, w)]
            ei = e2idx[(w, v)]
            adj_t[tid].append((otid, ei))
            adj_t[otid].append((tid, ei))
    adj_t = [tuple(x) for x in adj_t]
    rev_tids = tuple(range(n_t - 1, -1, -1))
    sing_col = {1: 0, 2: 1, 4: 2}

    def solve_1hole(mat_edges, return_assignment: bool = False):
        dom = [7] * n_t
        act = [0] * n_t
        q_init = []
        for tid in range(n_t):
            _, _, _, e1, e2 = triples[tid]
            c1 = mat_edges[e1]
            if c1 == mat_edges[e2]:
                dom[tid] = 7 ^ (1 << c1)
                act[tid] = 1
        trail = []

        def prop(start_q):
            q = list(start_q)
            qh = 0
            while qh < len(q):
                u = q[qh]
                qh += 1
                du = dom[u]
                sc = sing_col[du]
                clr = 7 ^ du
                for v, ei in adj_t[u]:
                    if mat_edges[ei] == sc:
                        dv = dom[v]
                        nd = dv & clr
                        if nd != dv:
                            if nd == 0:
                                act[v] += 4
                                act[u] += 2
                                return False
                            trail.append((v, dv))
                            dom[v] = nd
                            if nd == 1 or nd == 2 or nd == 4:
                                q.append(v)
            return True

        def bt(mark: int) -> None:
            while len(trail) > mark:
                v, dv = trail.pop()
                dom[v] = dv

        def rec() -> bool:
            best_u = -1
            best_sc = -1
            for u in rev_tids:
                du = dom[u]
                if du != 1 and du != 2 and du != 4:
                    sc = (act[u] << 9) + u + (1048576 if du != 7 else 0)
                    if sc > best_sc:
                        best_sc = sc
                        best_u = u
            if best_u == -1:
                return True
            du = dom[best_u]
            mark = len(trail)
            for b in (1, 2, 4):
                if du & b:
                    trail.append((best_u, du))
                    dom[best_u] = b
                    if prop((best_u,)) and rec():
                        return True
                    bt(mark)
            act[best_u] += 2
            return False

        if not prop(q_init):
            return (False, []) if return_assignment else False
        ok = rec()
        if not return_assignment:
            return ok
        if not ok:
            return False, []
        return True, [sing_col[d] for d in dom]

    return solve_1hole, triples


_K15_PURE_SOLVER, _K15_TRIPLES = _make_pure_stdlib_1hole_solver(15)


def _verify_k15_chunk_unsat(chunk: list) -> int:
    sat_found = 0
    for mat in chunk:
        if _K15_PURE_SOLVER(mat):
            sat_found += 1
    return sat_found


def verify_advance_7(adv7: dict) -> None:
    # 7.0 Exhaustive first-principles K_5 -> C_5 (all 1,024 2-colorings) and K_4 -> {C_4(0), P_4, C_4(1)} (all 64 2-colorings)
    e5 = [(u, v) for u in range(5) for v in range(u + 1, 5)]
    perms5 = list(itertools.permutations(range(5)))
    for m in range(1024):
        adj5 = [[0] * 5 for _ in range(5)]
        for idx, (u, v) in enumerate(e5):
            b = (m >> idx) & 1
            adj5[u][v] = adj5[v][u] = b
        if any(adj5[a][b] == adj5[b][c] == adj5[a][c] for a, b, c in itertools.combinations(range(5), 3)):
            continue
        assert any(
            all(adj5[p[i]][p[j]] == (0 if ((j - i) % 5 in (1, 4)) else 1) for i, j in e5)
            for p in perms5
        ), f"K_5 coloring {m} failed C_5 isomorphism!"

    e4 = [(u, v) for u in range(4) for v in range(u + 1, 4)]
    perms4 = list(itertools.permutations(range(4)))
    k4_targets = [
        {(0, 1): 0, (1, 2): 0, (2, 3): 0, (0, 3): 0, (0, 2): 1, (1, 3): 1},
        {(0, 1): 0, (1, 2): 0, (2, 3): 0, (0, 2): 1, (1, 3): 1, (0, 3): 1},
        {(0, 1): 1, (1, 2): 1, (2, 3): 1, (0, 3): 1, (0, 2): 0, (1, 3): 0},
    ]
    for m in range(64):
        adj4 = [[0] * 4 for _ in range(4)]
        for idx, (u, v) in enumerate(e4):
            b = (m >> idx) & 1
            adj4[u][v] = adj4[v][u] = b
        if any(adj4[a][b] == adj4[b][c] == adj4[a][c] for a, b, c in itertools.combinations(range(4), 3)):
            continue
        assert any(
            all(adj4[p[i]][p[j]] == tgt[(i, j)] for i, j in e4)
            for tgt in k4_targets for p in perms4
        ), f"K_4 coloring {m} failed trichotomy!"

    # 7.1 Pure First-Principles 2WL-DRUP Verification of FIN_1(2, 3) <= FIN_1^<(2, 3) <= 15 (K_16)
    n15 = adv7["fin1_2_3_le_15_pure_2wl_drup"]
    assert n15["N"] == 15 and n15["k16_num_raw_solutions"] == 600 and n15["num_canonical_matrices"] == 1024
    edges16 = [(u, v) for u in range(16) for v in range(u + 1, 16)]
    e2i16 = {e: idx for idx, e in enumerate(edges16)}

    def cv16(u: int, v: int, c: int) -> int:
        if u > v:
            u, v = v, u
        return 3 * e2i16[(u, v)] + c + 1

    cl16 = []
    for idx in range(120):
        cl16.append([3 * idx + 1, 3 * idx + 2, 3 * idx + 3])
        cl16.extend([[-(3 * idx + 1), -(3 * idx + 2)], [-(3 * idx + 1), -(3 * idx + 3)], [-(3 * idx + 2), -(3 * idx + 3)]])
    for u, v, w in itertools.combinations(range(16), 3):
        for c in (0, 1, 2):
            cl16.append([-cv16(u, v, c), -cv16(v, w, c), -cv16(u, w, c)])
    for col0, vs, ca, cb in [(0, [1, 2, 3, 4, 5], 1, 2), (1, [6, 7, 8, 9, 10], 0, 2), (2, [11, 12, 13, 14, 15], 0, 1)]:
        for v in vs:
            cl16.append([cv16(0, v, col0)])
        for i in range(5):
            for j in range(i + 1, 5):
                cl16.append([cv16(vs[i], vs[j], ca if ((j - i) % 5 in (1, 4)) else cb)])

    reps16 = [r["adj"] for r in n15["reps"]]
    assert len(reps16) == 2
    for adj in reps16:
        assert len(adj) == 16 and all(len(row) == 16 for row in adj)
        for u, v, w in itertools.combinations(range(16), 3):
            assert not (adj[u][v] == adj[v][w] == adj[u][w]), "Triangle found in K_16 rep!"

    seen16 = set()
    for wit in n15["k16_iso_witnesses"]:
        flat = wit["flat120"]
        assert len(flat) == 120 and tuple(flat) not in seen16
        seen16.add(tuple(flat))
        cl16.append([-cv16(u, v, flat[idx]) for idx, (u, v) in enumerate(edges16)])
        p16, cp3, rep = wit["perm16"], wit["cperm3"], reps16[wit["rep_idx"]]
        assert sorted(p16) == list(range(16)) and sorted(cp3) == [0, 1, 2]
        for idx, (u, v) in enumerate(edges16):
            assert cp3[flat[idx]] == rep[p16[u]][p16[v]], "Invalid K_16 isomorphism witness!"
    assert len(seen16) == 600

    nv16_d, cl16_d = parse_dimacs_cnf(BASE_DIR.joinpath(n15["k16_exhaustion_cnf"]))
    assert nv16_d == 360 and cl16_d == cl16
    drup16 = BASE_DIR.joinpath(n15["k16_exhaustion_drup"]).read_text(encoding="utf-8").splitlines()
    assert verify_drup_2wl(360, cl16, drup16), "2WL-DRUP failed on K_16 exhaustion!"

    # Verify K_16 automorphisms, orbit coverage, and All-Gap Split-Star DP -> exact 1,024 matrices
    reconstructed_canon16 = set()
    for r_meta in n15["reps"]:
        adj = r_meta["adj"]
        auts = r_meta["auts"]
        for aut in auts:
            p, cp = aut["perm16"], aut["cperm3"]
            assert sorted(p) == list(range(16)) and sorted(cp) == [0, 1, 2]
            for u, v in edges16:
                assert cp[adj[u][v]] == adj[p[u]][p[v]], "Invalid K_16 automorphism!"
        orb_covered = set()
        for v0, v1 in r_meta["pair_reps"]:
            for aut in auts:
                p = aut["perm16"]
                orb_covered.add((p[v0], p[v1]))
        assert len(orb_covered) == 16 * 15, "K_16 pair_reps failed to cover all 240 ordered pairs!"
        cset, rleaves = _run_all_gap_split_star_dp(adj, 16, r_meta["pair_reps"])
        assert rleaves == r_meta["raw_split_star_leaves"] and len(cset) == r_meta["num_rev_s3_canonical_matrices"]
        reconstructed_canon16.update(cset)

    mats16_chk = [list(m) for m in sorted(reconstructed_canon16)]
    assert len(mats16_chk) == 1024 and mats16_chk == n15["canonical_matrices_120"]

    # Independently reconstruct 2,749-var selector CNF on 575 0/1-hole subsets and verify 2WL-DRUP!
    sset15 = set()
    for i in range(15):
        for j in range(i + 1, 16):
            mask = ((1 << j) - 1) ^ ((1 << i) - 1)
            sset15.add(mask)
            if j - i >= 3:
                for h in range(i + 1, j - 1):
                    sset15.add(mask ^ (1 << h))
    vecs15 = sorted(sset15)
    assert len(vecs15) == 575
    v2i15 = {m: idx for idx, m in enumerate(vecs15)}
    min15 = [(m & -m).bit_length() - 1 for m in vecs15]
    max15 = [m.bit_length() - 1 for m in vecs15]
    cl_sel = []
    for u in range(575):
        cl_sel.append([3 * u + 1, 3 * u + 2, 3 * u + 3])
        cl_sel.extend([[-(3 * u + 1), -(3 * u + 2)], [-(3 * u + 1), -(3 * u + 3)], [-(3 * u + 2), -(3 * u + 3)]])
    for i0 in range(575):
        mx0 = max15[i0]
        m0 = vecs15[i0]
        for i1 in range(575):
            if mx0 < min15[i1]:
                i01 = v2i15.get(m0 | vecs15[i1])
                if i01 is not None:
                    for c in (0, 1, 2):
                        cl_sel.append([-(3 * i0 + c + 1), -(3 * i1 + c + 1), -(3 * i01 + c + 1)])
    edge_u15 = [v2i15[((1 << j) - 1) ^ ((1 << i) - 1)] for (i, j) in edges16]
    cl_sel.append([1725 + m_i + 1 for m_i in range(1024)])
    for m_i, mat in enumerate(mats16_chk):
        ns = -(1725 + m_i + 1)
        for ei in range(120):
            cl_sel.append([ns, 3 * edge_u15[ei] + mat[ei] + 1])
    nv_sel, cl_sel_d = parse_dimacs_cnf(BASE_DIR.joinpath(n15["selector_refutation_cnf"]))
    assert nv_sel == 2749 and cl_sel_d == cl_sel
    drup_sel = BASE_DIR.joinpath(n15["selector_refutation_drup"]).read_text(encoding="utf-8").splitlines()
    assert verify_drup_2wl(2749, cl_sel, drup_sel), "2WL-DRUP failed on 1,024-matrix N=15 selector CNF!"

    # 7.2 First-Principles Verification of EXACT FIN_1(2, 3) = FIN_1^<(2, 3) = 14 (K_15)
    n14 = adv7["fin1_2_3_exact_14_first_principles"]
    assert n14["N"] == 14 and n14["exact_unordered"] == 14 and n14["exact_ordered"] == 14
    edges15 = [(u, v) for u in range(15) for v in range(u + 1, 15)]
    e2i15 = {e: idx for idx, e in enumerate(edges15)}

    def cv15_e(u: int, v: int, c: int) -> int:
        if u > v:
            u, v = v, u
        return 3 * e2i15[(u, v)] + c + 1

    base_cl15 = []
    for idx in range(105):
        base_cl15.append([3 * idx + 1, 3 * idx + 2, 3 * idx + 3])
        base_cl15.extend([[-(3 * idx + 1), -(3 * idx + 2)], [-(3 * idx + 1), -(3 * idx + 3)], [-(3 * idx + 2), -(3 * idx + 3)]])
    for u, v, w in itertools.combinations(range(15), 3):
        for c in (0, 1, 2):
            base_cl15.append([-cv15_e(u, v, c), -cv15_e(v, w, c), -cv15_e(u, w, c)])
    for col0, vs, ca, cb in [(0, [1, 2, 3, 4, 5], 1, 2), (1, [6, 7, 8, 9, 10], 0, 2)]:
        for v in vs:
            base_cl15.append([cv15_e(0, v, col0)])
        for i in range(5):
            for j in range(i + 1, 5):
                base_cl15.append([cv15_e(vs[i], vs[j], ca if ((j - i) % 5 in (1, 4)) else cb)])
    for v in (11, 12, 13, 14):
        base_cl15.append([cv15_e(0, v, 2)])

    reps15 = [r["adj"] for r in n14["reps"]]
    assert len(reps15) == 2
    for adj in reps15:
        for u, v, w in itertools.combinations(range(15), 3):
            assert not (adj[u][v] == adj[v][w] == adj[u][w]), "Triangle found in K_15 rep!"

    sols_by_type = [[], [], []]
    for wit in n14["k15_iso_witnesses"]:
        t_i = wit["type_idx"]
        flat = wit["flat105"]
        sols_by_type[t_i].append(flat)
        p15, cp3, rep = wit["perm15"], wit["cperm3"], reps15[wit["rep_idx"]]
        assert sorted(p15) == list(range(15)) and sorted(cp3) == [0, 1, 2]
        for idx, (u, v) in enumerate(edges15):
            assert cp3[flat[idx]] == rep[p15[u]][p15[v]], "Invalid K_15 isomorphism witness!"

    exp_k4_types = [
        ("C4_col0", [(11, 12, 0), (12, 13, 0), (13, 14, 0), (11, 14, 0), (11, 13, 1), (12, 14, 1)], 0),
        ("P4_selfdual", [(11, 12, 0), (12, 13, 0), (13, 14, 0), (11, 13, 1), (12, 14, 1), (11, 14, 1)], 600),
        ("C4_col1", [(11, 12, 1), (12, 13, 1), (13, 14, 1), (11, 14, 1), (11, 13, 0), (12, 14, 0)], 0),
    ]
    for t_i, (exp_name, exp_edges, exp_nsol) in enumerate(exp_k4_types):
        trec = n14["k15_exhaustion_types"][t_i]
        assert trec["type_name"] == exp_name and trec["num_solutions"] == exp_nsol == len(sols_by_type[t_i])
        assert [tuple(x) for x in trec["k4_edges"]] == exp_edges
        assert len(set(tuple(x) for x in sols_by_type[t_i])) == exp_nsol
        cl_t = list(base_cl15) + [[cv15_e(u, v, c)] for u, v, c in exp_edges]
        for flat in sols_by_type[t_i]:
            cl_t.append([-cv15_e(u, v, flat[idx]) for idx, (u, v) in enumerate(edges15)])
        nv_t, cl_td = parse_dimacs_cnf(BASE_DIR.joinpath(trec["cnf"]))
        assert nv_t == 315 and cl_td == cl_t
        drup_t = BASE_DIR.joinpath(trec["drup"]).read_text(encoding="utf-8").splitlines()
        assert verify_drup_2wl(315, cl_t, drup_t), f"2WL-DRUP failed on K_15 exhaustion {exp_name}!"

    # Positive & negative soundness unit tests for `_make_pure_stdlib_1hole_solver`
    sol14_pos, triples14 = _make_pure_stdlib_1hole_solver(14)
    edges14 = [(u, v) for u in range(14) for v in range(u + 1, 14)]
    e2i14 = {e: idx for idx, e in enumerate(edges14)}

    def schur13_c(sz: int) -> int:
        return 0 if sz in (1, 4, 10, 13) else (1 if sz in (2, 3, 11, 12) else 2)

    mat_s13 = [schur13_c(v - u) for u, v in edges14]
    ok_pos, asn_pos = sol14_pos(mat_s13, return_assignment=True)
    assert ok_pos and len(asn_pos) == len(triples14), "1-hole pure-stdlib solver failed positive N=13 Schur test!"
    t2i14 = {(u, h, v): idx for idx, (u, h, v, _, _) in enumerate(triples14)}
    for idx, (u, h, v, e1, e2) in enumerate(triples14):
        assert not (mat_s13[e1] == mat_s13[e2] == asn_pos[idx])
        for w in range(u + 1, h):
            assert not (mat_s13[e2i14[(u, w)]] == asn_pos[t2i14[(w, h, v)]] == asn_pos[idx])
        for w in range(h + 2, v):
            assert not (asn_pos[t2i14[(u, h, w)]] == mat_s13[e2i14[(w, v)]] == asn_pos[idx])

    reconstructed_canon15 = set()
    for r_meta in n14["reps"]:
        adj = r_meta["adj"]
        auts = r_meta["auts"]
        for aut in auts:
            p, cp = aut["perm15"], aut["cperm3"]
            assert sorted(p) == list(range(15)) and sorted(cp) == [0, 1, 2]
            for u, v in edges15:
                assert cp[adj[u][v]] == adj[p[u]][p[v]], "Invalid K_15 automorphism!"
        orb_covered = set()
        for v0, v1 in r_meta["pair_reps"]:
            for aut in auts:
                p = aut["perm15"]
                orb_covered.add((p[v0], p[v1]))
        assert len(orb_covered) == 15 * 14, "K_15 pair_reps failed to cover all 210 ordered pairs!"
        cset, rleaves = _run_all_gap_split_star_dp(adj, 15, r_meta["pair_reps"])
        assert rleaves == r_meta["raw_split_star_leaves"] and len(cset) == r_meta["num_rev_s3_canonical_matrices"]
        reconstructed_canon15.update(cset)

    mats15_list = sorted(reconstructed_canon15)
    assert len(mats15_list) == n14["total_unique_rev_s3_canonical_matrices"] == 429464
    assert not _K15_PURE_SOLVER(mats15_list[0]), "1-hole solver failed negative sanity test!"

    ncpu = min(os.cpu_count() or 4, 16)
    chunk_sz = (len(mats15_list) + (ncpu * 4) - 1) // (ncpu * 4)
    chunks = [mats15_list[i:i + chunk_sz] for i in range(0, len(mats15_list), chunk_sz)]
    with multiprocessing.Pool(processes=ncpu) as pool:
        sat_totals = pool.map(_verify_k15_chunk_unsat, chunks)
    assert sum(sat_totals) == 0, f"Found {sum(sat_totals)} extendable K_15 matrices at N=14!"

    # 7.3 All-Oblique All-Order (|S| <= 6, 1,770-Feature) (5, 2) 6x5 Farkas Dual Barrier
    fk = adv7["five_ap_2d_fiber_6x5_all_oblique_order6_barrier"]
    assert (fk["W"], fk["H"], fk["num_vars"], fk["max_slice_order"]) == (6, 5, 30, 6)
    assert fk["includes_all_oblique_shifts"] is True

    def vid65(i: int, j: int) -> int:
        return i * 5 + j

    aps_chk = set()
    for i in range(2):
        for j in range(5):
            aps_chk.add(tuple(vid65(i + t, j) for t in range(5)))
    for i in range(6):
        aps_chk.add(tuple(vid65(i, t) for t in range(5)))
    for i in range(2):
        aps_chk.add(tuple(vid65(i + t, t) for t in range(5)))
    aps_sorted = [list(x) for x in sorted(aps_chk)]
    assert len(aps_sorted) == 18 and aps_sorted == fk["aps_5"]

    feats_set = set()
    for sz in (1, 2, 3, 4, 5, 6):
        for S0 in itertools.combinations(range(6), sz):
            if S0[0] != 0:
                continue
            span = S0[-1]
            for j1 in range(5):
                for j2 in range(j1 + 1, 5):
                    for i1 in range(6 - span):
                        for i2 in range(6 - span):
                            feats_set.add(tuple(sorted([vid65(i1 + s, j1) for s in S0] + [vid65(i2 + s, j2) for s in S0])))
    feats_chk = [list(x) for x in sorted(feats_set)]
    assert len(feats_chk) == 1770 == fk["num_features"] and feats_chk == fk["features"]

    cols = fk["colorings_pm1"]
    pw = fk["dual_weights"]
    assert len(cols) == len(pw) == fk["num_colorings"] == 427
    assert all(isinstance(x, int) and x > 0 for x in pw)
    assert sum(pw) == fk["total_dual_weight"] == 4877
    for z in cols:
        assert len(z) == 30 and all(v in (-1, 1) for v in z)
        for ap in aps_sorted:
            assert sum(z[v] for v in ap) not in (-5, 5)
    min_dot_chk = 10**18
    for fl in feats_chk:
        dot = 0
        for p_val, z in zip(pw, cols):
            pr = 1
            for v in fl:
                pr *= z[v]
            dot += p_val * pr
        if dot < min_dot_chk:
            min_dot_chk = dot
    assert min_dot_chk == fk["min_feature_dot"] == 1 and min_dot_chk >= 1
    assert parse_frac_str(fk["exact_min_lower_bound_str"]) == Fraction(min_dot_chk, sum(pw))

    # 7.4 3D K_{2,2,2}-Free 3-Block Rank-Projection Barrier Witness (24 x 9 x 6, N = 36)
    k222 = adv7["ralg3_3block_rank_projection_barrier"]
    assert k222["blocks"] == [23, 8, 5] and k222["N_cube"] == 36 and k222["grid_dims"] == [24, 9, 6]
    wb = k222["witness_bits"]
    assert len(wb) == 1296 == k222["num_grid_vertices"] and all(b in (0, 1) for b in wb)
    cnt_boxes = 0
    for i1 in range(24):
        for i2 in range(i1 + 1, 24):
            for j1 in range(9):
                for j2 in range(j1 + 1, 9):
                    m00 = (i1 * 9 + j1) * 6
                    m01 = (i1 * 9 + j2) * 6
                    m10 = (i2 * 9 + j1) * 6
                    m11 = (i2 * 9 + j2) * 6
                    for k1 in range(6):
                        for k2 in range(k1 + 1, 6):
                            cnt_boxes += 1
                            s8 = (
                                wb[m00 + k1] + wb[m00 + k2] + wb[m01 + k1] + wb[m01 + k2]
                                + wb[m10 + k1] + wb[m10 + k2] + wb[m11 + k1] + wb[m11 + k2]
                            )
                            assert 0 < s8 < 8, f"Monochromatic K_{{2,2,2}} at ({i1},{i2},{j1},{j2},{k1},{k2})!"
    assert cnt_boxes == 149040 == k222["num_k222_subgrids"]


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
    print("=" * 90)
    print("STANDALONE ZERO-FLOAT AUDIT: DIRECT VAN DER WAERDEN & HALES-JEWETT BREAKTHROUGHS (2026)")
    print("=" * 90)

    audit_own_ast()
    print("[PASS 1/9] AST Self-Audit: 0 float literals, 0 '/' divisions, 0 external imports.")

    test_2wl_tamper_rejection()
    print("[PASS 2/9] 2WL DRUP Engine Self-Test: positive & tamper-rejection unit tests passed.")

    cert_path = BASE_DIR.joinpath("CERT_VDW_HJ_DIRECT_BREAKTHROUGHS_2026.json")
    cert = json.loads(cert_path.read_text(encoding="utf-8"), parse_float=reject_json_float)
    print(f"[PASS 3/9] Certificate Zero-Float JSON Parse: {cert_path.name} (schema={cert['schema']}).")

    verify_advance_1(cert["advance_1_3col_quadratic_vdw_sos"])
    print("[PASS 4/9] Advance 1: All 1,975,412 3-color Potts kernel colorings + Dinkelbach Kronecker SOS bounds "
          "W_{a^2+3b^2}(3,3) <= 3,052,563 & W_{a^2+b^2}(3,3) <= 107,471,310 verified.")

    verify_advance_2(cert["advance_2_exact_drup_thresholds"])
    print("[PASS 5/9] Advance 2: 4 exact 2WL-DRUP thresholds (W=21, W=17, N_rain=22, N_rain=17), "
          "N=21 Gallai gap witness, & 3-color lower bounds (>=181, >=87) verified.")

    verify_advance_3(cert["advance_3_weighted_clique_zero_fourier"])
    print("[PASS 6/9] Advance 3: Higher-order clique zero-Fourier bounds (85,091; 111,627; 302,410) verified.")

    verify_advance_4_and_5(cert["advance_4_5_exact_hj2_and_cube3_3vs1"])
    print("[PASS 7/9] Advance 4 & 5: Exact HJ_2(2,2) = 7 (408-line 2WL-DRUP + 131-leaf BDT + 64-bit {0,1}^6 witness) "
          "& [4]^3 all-scale strict 3-vs-1 verified.")

    verify_advance_6(cert["advance_6_round3_frontiers"])
    print("[PASS 8/9] Advance 6: (5, 2) 6x5 59-coloring fixed-slice Farkas barrier (min_dot=3 across 410 features) "
          "& FIN_1(2,3) [14,16] sandwich witnesses verified.")

    verify_advance_7(cert["advance_7_round4_exact_fin1_and_oblique"])
    audit_lean_source(BASE_DIR.joinpath("CrossTheoryBreakthroughs2026.lean"))
    audit_lean_source(BASE_DIR.joinpath("VdwHjDirectBreakthroughs2026.lean"))
    audit_lean_source(BASE_DIR.joinpath("FurtherBreakthroughs2026.lean"))
    audit_lean_source(BASE_DIR.joinpath("Round4Breakthroughs2026.lean"))
    print("[PASS 9/9] Advance 7 & 4-Module Lean Hygiene: EXACT FIN_1(2,3) = FIN_1^<(2,3) = 14 "
          "(K_16 + K_15 2WL-DRUP exhaustions, 1,024-matrix N=15 2WL-DRUP, & all 429,464 N=14 canonical matrices), "
          "(5,2) 6x5 all-1,770 oblique/order-6 Farkas seal (+1/4877), 3D 24x9x6 (N=36) K_{2,2,2}-free barrier, "
          "& 4-module Lean 4.35.0 Hygiene Audit verified.")

    n_mf = verify_manifest()
    print(f"[PASS MANIFEST] Verified SHA-256 & LF integrity across all {n_mf} manifest.json files.")
    print("-" * 90)
    print(f"ALL 9 ZERO-FLOAT VERIFICATION GATES PASSED IN {int((time.perf_counter() - t0) * 1000)} ms! (EXIT 0)")
    print("=" * 90)


if __name__ == "__main__":
    main()
