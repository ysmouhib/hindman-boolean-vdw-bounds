#!/usr/bin/env python3
"""Fast AST, manifest LF/SHA-256, and 1-byte tamper-rejection tests for hindman-boolean-vdw-bounds."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import verify_all_cross_theory_2026 as v1
import verify_vdw_hj_breakthroughs_2026 as v2


class TestHindmanBooleanVerifier(unittest.TestCase):
    def test_zero_float_ast_and_lean_static_hygiene(self) -> None:
        v1.audit_own_ast()
        v2.audit_own_ast()
        for mod in (
            "CrossTheoryBreakthroughs2026.lean",
            "VdwHjDirectBreakthroughs2026.lean",
            "FurtherBreakthroughs2026.lean",
            "Round4Breakthroughs2026.lean",
        ):
            v2.audit_lean_source(ROOT / mod)

    def test_manifest_and_1byte_tamper_rejection(self) -> None:
        cnt = v1.verify_manifest()
        self.assertGreaterEqual(cnt, 34)
        manifest = json.loads((ROOT / "manifest.json").read_text(encoding="utf-8"))
        orig = manifest["files"][0]["sha256"]
        manifest["files"][0]["sha256"] = ("0" if orig[0] != "0" else "1") + orig[1:]
        with tempfile.TemporaryDirectory() as td:
            bad_mp = Path(td) / "manifest.json"
            bad_mp.write_bytes((json.dumps(manifest, indent=2) + "\n").encode("utf-8"))
            with self.assertRaises(AssertionError):
                v1.verify_manifest(bad_mp)

    def test_witness_farkas_and_drup_1byte_tamper_rejection(self) -> None:
        # 1. Tamper 1 entry in 12x7 3-color sharpness witness
        c1 = json.loads(
            (ROOT / "CERT_CROSS_THEORY_BREAKTHROUGHS_2026.json").read_text(encoding="utf-8"),
            parse_float=v1.reject_json_float,
        )
        v1.verify_breakthrough_1(c1["breakthrough_1_gr_dhj_collapse"])
        bad_b1 = copy.deepcopy(c1["breakthrough_1_gr_dhj_collapse"])
        w = bad_b1["sharpness_12x7_3col_witness_N17"]
        w[0][0] = (w[0][0] + 1) % 3
        with self.assertRaises(AssertionError):
            v1.verify_breakthrough_1(bad_b1)

        # 2. Tamper 1 entry in [4]^3 strict 3-vs-1 witness
        c2 = json.loads(
            (ROOT / "CERT_VDW_HJ_DIRECT_BREAKTHROUGHS_2026.json").read_text(encoding="utf-8"),
            parse_float=v2.reject_json_float,
        )
        v2.verify_advance_4_and_5(c2["advance_4_5_exact_hj2_and_cube3_3vs1"])
        bad_45 = copy.deepcopy(c2["advance_4_5_exact_hj2_and_cube3_3vs1"])
        c3 = bad_45["cube4_dim3_strict_3vs1"]
        bits = c3["witness_64bits"]
        if isinstance(bits, list):
            bits[0] = 1 - bits[0]
        else:
            c3["witness_64bits"] = ("1" if bits[0] == "0" else "0") + bits[1:]
        with self.assertRaises(AssertionError):
            v2.verify_advance_4_and_5(bad_45)

        # 3. Tamper 1 weight in 59-coloring Farkas dual (Advance 6)
        v2.verify_advance_6(c2["advance_6_round3_frontiers"])
        bad_6 = copy.deepcopy(c2["advance_6_round3_frontiers"])
        fk = bad_6["five_ap_2d_fiber_6x5_fixed_slice_barrier"]
        fk["dual_weights"][0] = 0
        with self.assertRaises(AssertionError):
            v2.verify_advance_6(bad_6)

        # 4. Tamper 1 literal in fin1_ordered_m2_r2_eq_5.drup
        nv, cls = v1.parse_dimacs_cnf(ROOT / "fin1_ordered_m2_r2_eq_5.cnf")
        drup = (ROOT / "fin1_ordered_m2_r2_eq_5.drup").read_text(encoding="utf-8").splitlines()
        self.assertTrue(v1.verify_drup_2wl(nv, cls, drup))
        idx = next(i for i, ln in enumerate(drup) if ln.strip() and not ln.strip().startswith("d") and ln.strip() != "0")
        toks = drup[idx].split()
        toks[0] = str(-int(toks[0]))
        self.assertFalse(v1.verify_drup_2wl(nv, cls, drup[:idx] + [" ".join(toks)] + drup[idx + 1:]))


if __name__ == "__main__":
    unittest.main()
