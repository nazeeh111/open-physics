"""Generate the Lean records in the same coordinates as the rectangle tape."""
import argparse
import gzip
import json
import re
import sys
from pathlib import Path

BOUNDED = [f"B{i:02d}" for i in range(1, 45)]
FREE = [f"T{i:02d}" for i in range(1, 10)] + [f"U{i:02d}" for i in range(1, 25)]
KIND = {"B": "bounded", "T": "tail", "U": "unrestricted"}
WIDTH = {"B": 54, "T": 24, "U": 47}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def pack(values, width):
    out = 0
    for n in reversed(values):
        need(type(n) is int and 0 <= n < 2**width, "packed field overflow")
        out = (out << width) | n
    return out


def triple(a, b, d):
    return pack([a, abs(b), d], 42) + (int(b < 0) << 126)


def encode(g, raw):
    k, atoms = g["kind"], g["atoms"]
    need(len(set(atoms)) == len(atoms) and all(a.startswith(k) for a in atoms), "atom list")
    count = (2 if k == "B" else 3)*len(atoms) + WIDTH[k]
    need(len(raw) == 4 and all(len(v) == count for v in raw), "vertex dimension")
    need(all(type(a) is int for v in raw for a in v), "non-integer input")
    weights = [0]*(4*(88 if k == "B" else 33))
    for i, a in enumerate(atoms):
        for corner, v in enumerate(raw):
            if k == "B":
                for flip in (0, 1):
                    weights[4*(2*BOUNDED.index(a)+flip)+corner] = v[2*i+flip]
            else:
                weights[4*FREE.index(a)+corner] = triple(*v[3*i:3*i+3])
    rest = [2*abs(v[j]) + int(v[j] < 0) for j in range(-WIDTH[k], 0) for v in raw]
    return pack(weights, 64 if k == "B" else 128), pack(rest, 64)


def name(tag, i):
    return f"r{tag}_{i:04d}"


def header(*imports):
    return [*(f"import CQC.{f}" for f in imports), "", "set_option maxRecDepth 16384",
            "set_option maxHeartbeats 4000000", "", "namespace CQC.Cover.Boxes.Recorded", ""]


def save(out, module, lines):
    path = out / (module + ".lean")
    path.write_text("\n".join([*lines, "", "end CQC.Cover.Boxes.Recorded", ""]))


def records(folder, out, tiny=False):
    files = sorted(folder.glob("*.gz"))
    names = {}
    modules = []
    first = header("TileEntry")
    seen = set()
    for f in files:
        k = f.stem[0]
        need(k in KIND and re.fullmatch("[BTU][0-9]{2}", f.stem), f.name)
        g = json.loads(gzip.decompress(f.read_bytes()))
        need(set(g) == {"kind", "atoms", "rectangles"} and g["kind"] == k, "invalid archive")
        lines = header("TileEntry")
        for idx, (box, vs) in enumerate(g["rectangles"], 1):
            label = name(f.stem, idx)
            need(len(box) == 4 and all(type(n) is int and n >= 0 for n in box), "bounds")
            need(tuple(box) not in names, "duplicate tile")
            names[tuple(box)] = label
            w, p = encode(g, vs)
            record = (f"def {label} : Entry :=\n  ⟨⟨{','.join(map(str,box))}⟩,.{KIND[k]},"
                      f"\n   0x{w:x},\n   0x{p:x},by decide +kernel,by decide +kernel⟩\n")
            lines.append(record)
            if k not in seen:
                first.append(record)
                seen.add(k)
        if not tiny:
            mod = "Record" + f.stem
            modules.append(mod)
            save(out, mod, lines)
    need(len(names) == 1753 and len(files) == 26 and seen == set(KIND), "catalogue shape")
    if tiny:
        save(out, "TileTiny", first)
    return names, modules


def labels(out):
    lines = header("TileLabels")
    for k, inputs in [("Bounded", BOUNDED), ("Free", FREE)]:
        lines.append(f"def index{k} : Fixed.{k}Label → Fin {len(inputs)}")
        lines.extend(f"  | .{label} => {i}" for i, label in enumerate(inputs))
        lines.append("")
    save(out, "TileIndex", lines)


def route(out, directory, names, modules):
    sys.path.insert(0, str(directory.parent.resolve()))
    from coverdata import plan
    slices = list(plan(list(names)))
    need(len(slices) == 250, "unexpected number of slabs")
    used = set()
    grouped = []
    lines = header("TileRoute", *modules)
    for start in range(0, len(slices), 12):
        key = f"slab{start//12:02d}"
        grouped.append(key)
        part = []
        for bot, top, edge, boxes in slices[start:start+12]:
            chosen = [names[tuple(b)] for b in boxes]
            used.update(chosen)
            part.append(f"  ⟨{bot},{top},{edge},[{','.join(chosen)}]⟩")
        lines += [f"def {key} : List Visit := [", ",\n".join(part) + "]",
                  f"theorem {key}_ok : {key}.map Visit.slice = Geometry.group{start//12:02d} := rfl", ""]
    need(used == set(names.values()), "unused rectangle")
    lines += ["def itinerary : List Visit :=", "  " + " ++\n  ".join(grouped), "",
              "theorem itinerary_ok : itinerary.map Visit.slice = Geometry.strips := by",
              "  simp only [itinerary,List.map_append,Geometry.strips,",
              "    " + ",\n    ".join(f"{k}_ok" for k in grouped) + "]"]
    save(out, "TileItinerary", lines)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("tiles", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--sample", action="store_true")
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    labels(args.out)
    names, modules = records(args.tiles, args.out, args.sample)
    if not args.sample:
        route(args.out, args.tiles, names, modules)
    print(f"Encoded {len(names)} rectangles from 26 groups")


if __name__ == "__main__":
    main()
