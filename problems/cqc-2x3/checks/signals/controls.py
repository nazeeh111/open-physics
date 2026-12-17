"""Boundary, singularity and corruption controls for the sharp certificate."""
import importlib.util
import json
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("sharp", HERE / "sharp.py")
sharp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sharp)


def reject(action, phrase):
    try:
        action()
    except ValueError as exc:
        if phrase in str(exc):
            return
        raise
    raise ArithmeticError("accepted defective input")


def main():
    for matrix, rank in [
        ([[0, 0], [0, 0]], 0),
        ([[0, 0], [0, 7]], 1),
        ([[4, -6], [-6, 9]], 1),
        ([[5, 2], [2, 1]], 2),
    ]:
        if sharp.rank_psd(matrix) != rank:
            raise ArithmeticError("rank error")
    reject(lambda: sharp.rank_psd([[0, 2], [2, 3]]), "nonzero row")
    reject(lambda: sharp.rank_psd([[1, 2], [2, 1]]), "negative pivot")
    reject(lambda: sharp.unpack([0, [1]], 1), "bad denominator")
    reject(lambda: sharp.unpack([1, [1.0]], 1), "bad row")
    source = HERE / "sharp.json"
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / source.name
        for j in range(3):
            data = json.loads(source.read_bytes())
            data[j][1][0] += 1
            path.write_text(json.dumps(data))
            reject(lambda: sharp.check(path), "coefficient error")
    print("Matrix controls passed. Rejected changes in all three blocks.")


if __name__ == "__main__":
    main()
