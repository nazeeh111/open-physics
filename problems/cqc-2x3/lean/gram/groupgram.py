"""Generate the cap Gram matrices from their published numeric witnesses."""
from pathlib import Path
from hashlib import sha256
from packgram import prepare, lean, require
import json
import gzip
import argparse


def generate(path, out):
    name = path.stem
    require(name in ('H00', 'H01'), name)
    data = json.loads(gzip.decompress(path.read_bytes()))
    require(data['id'] == name and len(data['forms']) == 7, name)
    require(type(data["den"]) is int and data["den"] > 0, 'cap denominator')
    for b, f in enumerate(data['forms']):
        rows, cols, pivot, radius = prepare(f)
        module = f'Gram{name}Block{b}'
        content = "import CQC.GramPacked\n\n"
        content += "set_option maxRecDepth 12000\nset_option maxHeartbeats 10000000\n"
        content += lean(rows, cols, module)
        file = out / (module + '.lean')
        file.write_text(content)
        print(sha256(content.encode()).hexdigest(), module, len(rows), radius, flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument("source", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    for tag in ("H00", "H01"):
        generate(a.source / (tag + '.gz'), a.out)
