"""The two fixed comparisons for z at least .9995."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import grams


def verify():
    for i, x in enumerate((500, 0)):
        name = "H0" + str(i)
        a = grams.read_file(grams.HERE / "endpoints" / (name + ".gz"))
        head, blocks, count = grams.verify(a)
        # S_N and Gamma_D in the unbounded convention with C=U o V.
        # The Gamma term is the single square of U - V - (7/100) C.
        N = [11140,300000,x,0,0,0,0,0]
        D = [10000,-10000,0,-700,10000,0,0,700,0,0,49,0,0,0]
        grams.require(head == [name,99500000,500000,10000,*N,*D,150],
                      "large-mean comparison")
        print(name, blocks, "positive matrices,", count, "coefficient groups", flush=True)


if __name__ == "__main__":
    verify()
