#!/usr/bin/env python3
"""Master zero-float stdlib verification entrypoint for hindman-boolean-vdw-bounds."""
import verify_all_cross_theory_2026 as v1
import verify_vdw_hj_breakthroughs_2026 as v2

if __name__ == "__main__":
    v1.main()
    v2.main()
