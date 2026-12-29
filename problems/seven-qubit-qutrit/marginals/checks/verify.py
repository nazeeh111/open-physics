"""Read the exact certificates and verify all inequalities in the paper."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import examples
import facets
import layers
import weighted
import printed


def verify(folder):
    examples.run()
    recovered = facets.verify(folder)
    stats, raw = weighted.verify(folder)
    printed.weighted(folder, stats)
    cases = layers.load(folder / "layers.txt")
    printed.check(folder, recovered, cases)
    digest = [layers.fingerprint(raw)]
    for m, section in sorted(cases.items()):
        _, rows = layers.compute(m, section)
        digest.append(layers.fingerprint(rows))
    if digest != (folder / "residuals.txt").read_text("ascii").splitlines():
        raise ValueError("the coefficient lists have changed")
    print("All exact certificate inequalities passed.")


if __name__ == "__main__":
    verify(HERE.parent / "data")
