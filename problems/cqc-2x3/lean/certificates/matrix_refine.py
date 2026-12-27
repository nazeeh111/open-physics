"""Tighten insufficient matrix enclosures by subdividing the original leaves.

This is a search for candidate Lean inputs. It neither changes the trial
functions nor discards parts of the domain. The initial orders come from
matrix_guides.py. The returned tree uses the same two permutations at each
of the nine controls on every descendant of an original leaf.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import matrix_reference as ref
import matrix_replay as replay
import matrix_guides as guides
from jet_reference import need, UNIT, check_controls


def children(direction, x, y):
    first = direction == "first"
    need(first or direction == "second", "split direction")
    l, h = x if first else y
    m = (l+h)//2
    need(l < m < h, "degenerate split")
    return (((l, m), y), ((m, h), y)) if first else ((x, (l, m)), (x, (m, h)))


def refine(name, data, labels, proposal, max_depth=14):
    box, vertices = data
    need(box == proposal["box"], name+" coordinates")
    terms = replay.truncations(name, box)
    replay.render(name, proposal, terms)
    code = name[1]
    bad = []
    low, high, bottom, top = box

    def visit(t, x, y, level):
        if len(t) == 2:
            tables = ref.prepare(code, *ref.read(code, labels, box, vertices, x, y), terms)
            margin = None
            for index, (table, schedule) in enumerate(zip(tables, t, strict=True)):
                ok, result = check_controls(table, schedule)
                if not ok:
                    bad.append((x, y, index, result))
                    break
                margin = result if margin is None else min(margin, result)
            else:
                return t, 1, level, margin
            need(level < max_depth, (name, "depth limit", bad[-1]))
            dx = (high-low)*(x[1]-x[0])
            dy = (top-bottom)*(y[1]-y[0])
            direction = "first" if dx >= dy else "second"
            left = right = t
        else:
            direction, left, right = t
        a, b = children(direction, x, y)
        L, lc, ld, lm = visit(left, *a, level+1)
        R, rc, rd, rm = visit(right, *b, level+1)
        return [direction, L, R], lc+rc, max(ld, rd), min(lm, rm)

    tree, leaves, depth, least = visit(proposal["tree"], (0, UNIT), (0, UNIT), 0)
    need(leaves == proposal["leaves"]+len(bad) and least > 0, "leaf count or pivot")
    out = dict(box=box, tree=tree, leaves=leaves, depth=depth)
    replay.render(name, out, terms)
    return out, least, bad


def check_subdivision(old, new):
    """Each original split and all of the inherited orders must be present."""
    if len(old) == 3:
        need(len(new) == 3 and new[0] == old[0], "lost split")
        check_subdivision(old[1], new[1])
        check_subdivision(old[2], new[2])
    elif len(new) == 2:
        need(new == old, "changed pivot order")
    else:
        need(len(new) == 3 and new[0] in ("first", "second"), "invalid subdivision")
        check_subdivision(old, new[1])
        check_subdivision(old, new[2])


def prepare(directory, destination, group=None):
    folder = guides.COVER
    guides.validate_inputs(folder)
    headers = guides.data_headers(folder)
    codes = [p.stem for p in sorted((folder/"tiles").glob("*.gz"))]
    if group:
        need(group in codes, "unknown group")
        codes = [group]
    destination.mkdir(parents=True, exist_ok=False)
    n = old_count = new_count = changed = 0
    minimum = None
    for code in codes:
        rows, labels = ref.rows(folder, code, headers)
        for start in range(0, len(rows), 16):
            file = f"{code}.{start+1}.json"
            raw = (directory / file).read_bytes()
            original = json.loads(raw)["entries"]
            entries, failures = {}, {}
            for i, row in enumerate(rows[start:start+16], start+1):
                name = f"r{code}_{i:04d}"
                plan = original[name]
                out, margin, bad = refine(name, row, labels, plan)
                check_subdivision(plan["tree"], out["tree"])
                entries[name] = out
                if bad:
                    failures[name] = bad
                    changed += 1
                n += 1
                old_count += plan["leaves"]
                new_count += out["leaves"]
                minimum = margin if minimum is None else min(margin, minimum)
            need(original.keys() == entries.keys(), "unexpected group members")
            with (destination / file).open("x") as f:
                json.dump(dict(source=sha256(raw).hexdigest(), entries=entries, splits=failures),
                          f, sort_keys=True, separators=(",", ":"))
                f.write("\n")
            print(file, n, old_count, new_count, changed, minimum, flush=True)
    if group is None:
        need((n, old_count) == (1753, 5600), "input coverage")
    print(f"Retained {n} records and refined {changed}. The {old_count} initial leaves "
          f"gave {new_count} leaves with minimum pivot numerator {minimum}.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("guides", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--group")
    args = parser.parse_args()
    prepare(args.guides, args.destination, args.group)
