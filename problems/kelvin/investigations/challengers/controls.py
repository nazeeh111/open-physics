"""A15 and one parallel triangular seam, solved with the crossing solver."""
import sys
from pathlib import Path
from stacks import stack
from solve import run

if __name__=='__main__':
    path=Path(sys.argv[1])
    assert not path.exists()
    for word in (sys.argv[2:] or ('S','ST')):
        run(path,word,*stack(word))
