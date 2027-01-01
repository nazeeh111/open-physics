"""Test the transcript reader, both orientations and every join of the six bands."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import verify_physical as physical
import reach_geometry as geo


def require(test, reason):
    if not test:
        raise ValueError(reason)


def refuse(action, *args):
    try:
        action(*args)
    except ValueError:
        return
    raise ValueError("accepted a damaged record")


def run():
    text = (HERE/"hosted/physical.txt").read_text()
    expected = physical.group_reports(text)
    require(len(expected) == 209, "module count")
    damaged = [
        text.replace("Quot.sound", "sorryAx", 1),
        text.replace("Classical.choice", "Lean.ofReduceBool", 1),
        text.replace("propext", "arbitrary", 1),
        text.replace("JOIN Projected ", "JOIN JoinedPurity ", 1),
        text.replace("JOIN LightPurity ", "JOIN ../LightPurity ", 1),
        text.replace("JOIN RestoredRows ", "JOIN RestoredRows x", 1),
        text.split("\n", 1)[1],
        text + text.splitlines()[0]+"\n",
    ]
    for t in damaged:
        require(t != text, "mutation failed")
        refuse(physical.group_reports, t)
    _, rows = geo.read_inputs(HERE.parents[1]/"checks/cover")
    used = 0
    for name, region in geo.PARTS.items():
        original = geo.tiles(rows, region)
        for i, (a, b, d, e) in original.items():
            # Removing even one unit of width or height must invalidate the band.
            require(b-a > 1 and e-d > 1, name)
            refuse(geo.tiles, {**original, i: (a+1,b,d,e)}, region)
            refuse(geo.tiles, {**original, i: (a,b,d,e-1)}, region)
            used += 1
    require(used == 256, "cover size")
    print("Rejected eight damaged transcripts and 512 one-unit gaps across all six bands.")


if __name__ == "__main__":
    run()
