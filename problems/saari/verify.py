"""Run the replayable calculations for the Saari manuscript.

Run in an ordinary Python environment with SymPy installed. The large exact
projection also invokes a C++17 compiler. See VERIFY.md for additional runs.
"""
import argparse
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Do not disable assertions when running certificates.")

HERE = Path(__file__).resolve().parent
GEOMETRY = "notes/geometry"
# The standard checks include the exact projection. Additional older proofs and
# their numerical cross-checks run only in the comparisons group.
GROUPS = {
    "mechanics": [
        ("checks/contact", "bounds.py"),
        ("checks/shell", "check128.py"),
        *[("notes/continuation", name + ".py") for name in
          ("check_shell", "check_hill", "check_identities")],
        ("notes/clusters", "check_triple.py"),
    ],
    "jets": [
        ("checks/jets", "check.py"),
        ("checks/jets", "families.py"),
        ("checks/jets", "crosscheck.py"),
        ("checks/jets", "-m", "unittest", "discover", "-v"),
        ("visualization", "trajectory.py"),
    ],
    "boundary": [
        (GEOMETRY, name + ".py") for name in (
            "check_adjacent", "check_infinity", "check_two", "check_disjoint",
            "check_triangle", "check_conic", "check_residue", "check_lower",
            "check_path_active", "check_path_local", "check_path_independent",
            "check_incidence", "check_star_line",
        )
    ],
    "curves": [
        (GEOMETRY, name + ".py") for name in (
            "check_scalar", "check_adjacent_resonance", "check_adjacent_orders",
            "star0", "star1", "starlog", "check_cycle_contact",
            "check_tied_cycle", "check_three", "check_star_slow", "check_star_norm",
            "check_star_fast", "check_star_series", "check_star_scalar",
            "check_star_collinear", "check_rank_equal",
        )
    ],
    "projection": [(GEOMETRY, "check_rank_separation.py")],
    "comparisons": [
        *[(GEOMETRY, name + ".py") for name in (
            "check_cycles", "check_direct", "forced_check", "check_star",
            "check_surface_equal", "check_surface_path", "check_surface_single",
            "check_surface_star", "path_n",
        )],
        (GEOMETRY, "path_exact.py", "0"),
        (GEOMETRY, "path_exact.py", "1"),
    ],
}
STANDARD = tuple(name for name in GROUPS if name != "comparisons")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", nargs="*", metavar="GROUP",
                        help="Choose from " + ", ".join(GROUPS) + " or all")
    parser.add_argument("--list", action="store_true", help="List commands without running")
    args = parser.parse_args()
    selected = args.groups or STANDARD
    if selected == ["all"]:
        selected = list(GROUPS)
    for group in selected:
        if group not in GROUPS:
            parser.error(f"Unknown group {group!r}")
    count = 0
    for group in selected:
        for path, *cmd in GROUPS[group]:
            print(f"[{group}] {path}  python3 -B {' '.join(cmd)}", flush=True)
            if not args.list:
                subprocess.run([sys.executable, "-B", *cmd], cwd=HERE / path, check=True)
            count += 1
    print(f"{count} commands {'listed' if args.list else 'passed'}", flush=True)


if __name__ == "__main__":
    main()
