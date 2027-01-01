"""Resume a specific set of interrupted disks, after row_snapshot --restore."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import kernel_batch as k
import row_snapshot
from record_replay import require


def selected(rows, data):
    cfg = json.loads((k.HERE/"batches/resume.json").read_bytes())
    chosen, = k.partition(rows, cfg["addresses"], 1)
    pairs = data["single"]["M"]
    for i in chosen:
        require(i in pairs and cfg["only"][str(i)] == "D", i)
        have = 0
        need = 0
        for j, n, body in k.stages(i, rows[i]):
            if j != 1:
                continue
            if n in data["proofs"]:
                require("Part" in n and data["proofs"][n]["source"] == body, n)
                have += 1
            else:
                need += 1
        require(have and need, i)
        print(i, "reused", have, "new", need)
    return chosen


if __name__ == "__main__":
    data, _ = row_snapshot.inspect()
    temp = Path(sys.argv[1]).resolve()
    stage, dest, lib = temp/"disk-inputs", temp/"joined", temp/"library"
    stage.mkdir()
    k.run_table.generate(stage)
    rows = k.archive(stage)
    chosen = selected(rows,data)
    chosen.sort(key=lambda i: (len(k.modules(i,rows[i])),i))
    print("ASSIGNED", json.dumps(k.partition(rows,chosen,1)[0]), flush=True)
    missing = []
    with (dest/"accepted.jsonl").open("x") as trace:
        for i in chosen:
            if not k.run_one(lib,dest,i,rows[i],trace,1800,"D",data["proofs"]):
                missing.append(i)
    print("INCOMPLETE", sorted(missing), flush=True)
    require(not missing, "interrupted disks still need proof")
