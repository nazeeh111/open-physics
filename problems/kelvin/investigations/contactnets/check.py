"""One-process exact replay of all finite calculations."""
import apex
import boundary
import reduce
import spines


if __name__ == "__main__":
    spines.check()
    boundary.check()
    apex.check(*reduce.check())
