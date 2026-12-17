"""Boundary, singularity and corruption controls for the qutrit certificate."""

import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("certificate", HERE / "certificate.py")
certificate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(certificate)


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
        if certificate.rank_psd(matrix) != rank:
            raise ArithmeticError("rank error")
    reject(lambda: certificate.rank_psd([[0, 2], [2, 3]]), "nonzero row")
    reject(lambda: certificate.rank_psd([[1, 2], [2, 1]]), "negative pivot")
    reject(lambda: certificate.unpack([0, [1]], 1), "bad denominator")
    reject(lambda: certificate.unpack([1, [1.0]], 1), "bad row")

    source = HERE / "grams.json"
    for j in range(3):
        data = json.loads(source.read_bytes())
        data[j][1][0] += 1
        reject(lambda data=data: certificate.check(data), "coefficient mismatch")
    print("Matrix controls passed. Rejected changes in all three blocks.")


if __name__ == "__main__":
    main()
