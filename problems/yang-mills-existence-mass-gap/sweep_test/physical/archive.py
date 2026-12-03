"""Package the twelve physical-time raw CSVs as a deterministic ZIP."""
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
import sys

from run import CASES


if __name__=="__main__":
    folder,destination = map(Path,sys.argv[1:])
    names = sorted(f"L{l}-b{beta}-{j}.csv" for l,beta in CASES for j in range(4))
    with ZipFile(destination,"x") as archive:
        for name in names:
            entry = ZipInfo(name,date_time=(1980,1,1,0,0,0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry,(folder/name).read_bytes(),compress_type=ZIP_DEFLATED,
                             compresslevel=9)
