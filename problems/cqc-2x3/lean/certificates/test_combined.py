"""Negative controls for the regional plan. No numerical decision is imported."""
from pathlib import Path
import argparse
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import combined_map as chart
import direction_log
import matrix_table
import remaining_rows as rem
from record_replay import require


def reject(f):
    try:
        f()
    except ValueError:
        return
    raise ValueError("accepted a corrupted input")


def geometry(rows):
    chart.verify(rows)
    original = chart.inputs(rows)
    require(chart.grid(original) == 735, "common grid")
    for k in original:
        boxes = original.copy()
        a, b, c, d = boxes.pop(k)
        reject(lambda: chart.grid(boxes))
        boxes[k] = (a, b-1, c, d)
        reject(lambda: chart.grid(boxes))
    print("Rejected all 21 omissions and all 21 single-unit cuts.")


def intervals(rows):
    for a, b in [(-1, 0), (0, 0), (1, 0), (1752, 1754), (True, 2)]:
        reject(lambda: list(rem.generate(rows, a, b)))
    for a, b, new in [(72, 73, 0), (1272, 1283, 0), (1278, 1290, 5),
                      (0, 1, 1), (1752, 1753, 1)]:
        plan = list(rem.generate(rows, a, b))
        require(rem.audit(rows, plan, a, b) == (new, 1), "short interval")
        forged = plan[:-1]+[("PendingApplication", rem.application(0, 1753))]
        reject(lambda: rem.audit(rows, forged, a, b))
    full = list(rem.generate(rows, 0, 1753))
    require(len(full) == 3576 and rem.audit(rows, full, 0, 1753) == (1732, 110),
            "complete plan")

    def wrong(items):
        reject(lambda: rem.audit(rows, items, 0, 1753))

    wrong(full[1:])
    wrong(full[:1]+full)
    wrong(full[:-2]+full[-1:])
    wrong(full[:-1]+[("PendingApplication", rem.application(0, 1752))])
    changed = full.copy()
    k, body = changed[0]
    changed[0] = (k, body.replace(rows[0][0], rows[1][0]))
    wrong(changed)
    changed = full.copy()
    i = next(i for i, (_, text) in enumerate(full) if "Combined.complete 1272 " in text)
    k, body = changed[i]
    changed[i] = (k, body.replace("Combined.complete 1272 ", "Combined.complete 1273 "))
    wrong(changed)
    print("Checked the interval schedule and rejected malformed or incomplete proofs.")


def logs():
    lines = direction_log.LOG.read_text().splitlines(keepends=True)
    data = direction_log.registered()
    require(direction_log.check(lines, data) == "".join(lines), "directions")
    for change in [lines[:-1], lines+[lines[0]], lines[:-1]+[lines[-1].strip()],
                   [lines[0].replace("accepted", "rejected")]+lines[1:],
                   [lines[0].replace("tight", "bad").replace("plain", "tight")]+lines[1:],
                   [lines[0].replace("-0", "-1")]+lines[1:]]:
        reject(lambda: direction_log.check(change, data))
    print("Rejected six damaged transcripts.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="directory prepared by combined_replay.py")
    d = p.parse_args().directory
    records = matrix_table.load(d/"plans", d/"CQC")
    geometry(records)
    intervals(records)
    logs()
    print("These are consistency checks. Run the Lean build separately.")
