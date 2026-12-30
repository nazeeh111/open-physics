"""Check declaration inventory and compiler dependencies. No imported Python libraries."""

from pathlib import Path
import re
import sys


def audit(source, log):
    code = source.read_text()
    terms = re.findall(r"^theorem (\w+)", code, re.M)
    certificates = re.findall(r"^#print axioms (\w+)", code, re.M)
    if not terms or terms != certificates or len(terms) != len(set(terms)):
        raise ValueError("Missing, repeated or unmatched declaration")
    if re.search(r"\b(sorry|admit|axiom|native_decide|nativeDecide|unsafe|set_option)\b", code):
        raise ValueError("Unsupported command in source")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, line in zip(terms, log.read_text().splitlines(), strict=True):
        decl = "'SpectralWindow." + name + "' "
        if line == decl + "does not depend on any axioms":
            continue
        proof = re.fullmatch(re.escape(decl) + r"depends on axioms: \[([^\]]+)\]", line)
        if not proof or not set(proof[1].split(", ")) <= allowed:
            raise ValueError(f"Unexpected dependency for {name}: {line}")
    print(f"{source.name} checked {len(terms)} declarations.")


if __name__ == "__main__":
    base = Path(__file__).resolve().parent
    names = sys.argv[1:] or ["SpectralWindow"]
    for stem in names:
        audit(base / (stem + ".lean"), base / (stem + ".log"))
