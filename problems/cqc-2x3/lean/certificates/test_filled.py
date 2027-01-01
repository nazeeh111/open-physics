"""Read the actual generated inputs and reject corruption of the five new rows."""
from pathlib import Path
import argparse
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import filled_replay as run
import filled_map
import matrix_table
import remaining_rows
from cap_replay import require


def reject(label, func, *args):
    try:
        func(*args)
    except ValueError:
        return
    raise ValueError("accepted a damaged "+label)


def check(dest):
    order, reports = run.resume(dest)
    require(len(order) == 788 and len(reports.splitlines()) == 6438, "resume")
    rows = matrix_table.load(dest/"plans", dest/"CQC")
    boxes = filled_map.inputs(rows)
    filled_map.grid(boxes)
    require(set(boxes) == remaining_rows.DONE.union(range(*run.INTERVAL)), "full union")
    for i in range(*run.INTERVAL):
        reject("missing row", filled_map.grid, {k: v for k, v in boxes.items() if k != i})
    wrong = list(rows)
    wrong[1292], wrong[1293] = wrong[1293], wrong[1292]
    reject("address exchange", filled_map.inputs, wrong)
    requests = list(remaining_rows.generate(rows, *run.INTERVAL))
    require(remaining_rows.audit(rows, requests, *run.INTERVAL) == (5, 1), "interval")
    for k in range(10):
        reject("missing decision", remaining_rows.audit, rows, requests[:k]+requests[k+1:],
               *run.INTERVAL)
    reject("different record", remaining_rows.audit, wrong, requests, *run.INTERVAL)
    reject("short report", run.record, dest, order, (dest/"earlier.txt").read_bytes()[:-500])
    print("Checked all 26 addresses. Rejected 18 damaged inputs, schedules or reports.")
    print("These checks test reconstruction. They do not invoke Lean.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="prepared proof directory")
    check(p.parse_args().directory.resolve())
