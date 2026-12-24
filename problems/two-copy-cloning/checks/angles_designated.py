"""One designated mate per mixed question. Use Python 3.11 or later.

Keep angles.py in the same directory. The distinguished side is Bob
at p and Bob (first table) or Alice (second table) at q. Prices are
integers in millionths, with the indicated cubic overrides.
"""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from angles import q, s, M, t, w, h, eta, bits, labels, idx, check2

if not __debug__:
    raise SystemExit("Use Python without -O")


SAME = {
    "e": [884246, 1270710, 1251676, 1151746, 726306, 1271353, 1016480, 1076538,
          943127, 1489654, 1775625, 1282666, 1256408, 1477334, 1604028, 1246212],
    "f": [1154272, 956103, 918206, 894779, 1420133, 930145, 1476444, 944249,
          1096999, 911494, 1463741, 909438, 949844, 870023, 1128870, 869977],
    "y": [68806, 123485],
    "z": [593826],
    "eb": [953052, 1106415, 790208, 826558, 474420, 890182, 998887, 953052,
           525198, 782029, 1441374, 920982, 826831, 842965, 1141753, 635999],
    "fb": [1049261, 1042915, 771751, 687323, 1572308, 1049174, 1387874, 1049261,
           891657, 913088, 1366291, 874072, 981582, 950738, 1166135, 952610],
    "P": [764881, 594824, 701371, 658161, 765872, 495754, 585130, 659239,
          594996, 417846, 701458, 310688, -364381, -135303, -92149, -434451],
    "Q": [773157, 542158, 597803, -472490],
    "R": [1000000, 592082, 1689289, 1032870, 580152, 384834, 1120045, 851735,
          1724028, 947322, 2598521, 1584607, 1053331, 747281, 1807284, 1293311],
    "K": [1000000, 1581186, 1581186, 1482395, 754113, 1070289, 915022, 1027410,
          754113, 915022, 1070289, 1027410, 1080105, 1162528, 1162528, 1122596],
    "K0": [1000000, 1443728, 1443728, 1307860, 670857, 1013531, 1093059, 976302,
           670857, 1093059, 1013531, 976302, 1021021, 1111515, 1111515, 1076070],
    "lam": [519937, 882167],
    "z0": [-105011],
    "mu": [970000, 970000],
    "z1": [629455],
    "n0": [0, -106634, 106547, 0],
    "odd": [0, 229941, 35347, 211263],
    "mat": [924460, 970000, 1017783, 412057, 715234, 491559, 35794, 313415,
            497294, 924460, 970000, 1017783, 498686, 975508, 868871, 152048,
            399849, 341987, 275037, 577997, 636135, 580083, 948799, 905568],
    "y0": [0, -170229, 628900, 325655, 161854, 331824, 0, 270032,
           553919, 383399, 584503, 360220, 320485, 514843, 454579, 722018],
}

DIFFERENT = {
    "e": [884912, 1195991, 1271854, 1138396, 719882, 1265798, 1016352, 1074327,
          958693, 1437864, 1778821, 1256819, 1164890, 1473061, 1607681, 1245312],
    "f": [1152712, 1012113, 899949, 900918, 1438729, 931561, 1388636, 945810,
          1083125, 935472, 1492221, 930588, 991122, 870793, 1159249, 870793],
    "y": [68140, 121275],
    "z": [685575],
    "eb": [953052, 1107202, 793820, 836783, 478744, 889944, 993415, 953052,
           497359, 821256, 1458800, 938351, 853224, 842713, 1111359, 623592],
    "fb": [1049261, 1035729, 818723, 680280, 1550396, 1049102, 1432635, 1049261,
           940996, 986193, 1196104, 929168, 951785, 928009, 1073919, 928066],
    "P": [767944, 596482, 666521, 697588, 767270, 492691, 544499, 697073,
          596800, 468971, 666679, 399744, -377445, -156384, -165656, -396373],
    "Q": [770759, 543011, 632581, -385260],
    "R": [1000000, 585813, 1716749, 927006, 582709, 384834, 1077066, 792268,
          1707651, 1034228, 2598521, 1617617, 1139286, 792075, 1777652, 1281162],
    "K": [1000000, 1404179, 1619060, 1435967, 776387, 1067448, 988174, 1022513,
          631463, 1012289, 1040846, 979424, 1066692, 1104732, 1119630, 1104525],
    "lam": [523559, 880646],
    "z0": [-103451],
    "mu": [970000, 970000],
    "z1": [562721],
    "n0": [0, -70197, 70038, 0],
    "odd": [0, 232705, 9352, 194220],
    "mat": [924460, 970000, 1017783, 411804, 711138, 483706, 45529, 332380,
            521003, 924460, 970000, 1017783, 497197, 999997, 940834, 150037,
            383965, 368600, 275585, 584046, 622633, 623431, 999999, 927905],
    "y0": [0, -171780, 634204, 324739, 166741, 338043, 0, 274421,
           555556, 384095, 588396, 365992, 323353, 521294, 465582, 740002],
}


def prices(cross):
    raw = DIFFERENT if cross else SAME
    d = {k: list(map(q, v)) for k, v in raw.items()}
    # Two local edge prices and their ordinary endpoint parts.
    for i in bits:
        r = 7*i
        d["e"][r] = w-(1-2*i)*d["y"][i]
        d["f"][r] = h-(1-2*i)*d["z0"][0]
        d["eb"][r] = w
        d["fb"][r] = h
        mu = d["mu"][i]
        d["mat"][9*i:9*i+3] = [mu*w, mu, mu*h]
    d["R"][5], d["R"][10] = t, s/2
    p, u, y = d["P"], d["Q"], d["y"]
    p[0] = 2*w + 1 - M - y[0] - u[0]
    p[5] = w + y[0] + u[0] - M
    u[1] = w + y[1] - M + p[0]
    p[10] = M - u[2]
    return d


def local(d, cross):
    r, k = d["R"], d["K"]
    assert (d["z"][0]+d["z0"][0]).sign() > 0
    assert (d["z"][0]-d["z0"][0]).sign() > 0
    for y in d["odd"]:
        assert (d["z1"][0]+y).sign() > 0
        assert (d["z1"][0]-y).sign() > 0
    for a, c, v, u in product(bits, repeat=4):
        i = idx(a, c, v, u)
        rr = r[idx(u, v, c, a) if cross else idx(c, a, u, v)]
        kk = k[idx(v, u, a, c)] if cross else d["K0"][idx(u, v, c, a)]
        assert r[i].sign() == rr.sign() == k[i].sign() == kk.sign() == 1
        assert (r[i]*rr-1).sign() >= 0 and (k[i]*kk-1).sign() >= 0
        # Free side. The lower matrix has no current-label dependence.
        lam, y, z = d["lam"][v], d["y"][v], d["z0"][0]
        p0, p1, p2 = lam*w-(1-2*v)*y, lam, lam*h-(1-2*v)*z
        check2(d["e"][i]-p0, 1-p1, d["f"][i]-p2, i in (0, 7))
        for m in bits:
            check2(p0+(1-2*m)*y-eta*w*w, p1-eta*w, p2+(1-2*m)*z-eta, m == v)
        # Designated side. The lower matrix ignores the last label.
        j = i//2
        p0, p1, p2 = d["mat"][3*j:3*j+3]
        check2(d["eb"][i]-p0, 1-p1, d["fb"][i]-p2, i in (0, 7))
        for m in bits:
            yn = d["y0"][2*j+m]
            zn = (1-2*c)*d["odd"][2*a+m]
            check2(p0+yn-eta*w*w, p1-eta*w, p2+zn-eta,
                   m == 0 and j in (0, 3))
    assert (r[0]-1).sign() == (k[0]-1).sign() == 0
    assert ((k if cross else d["K0"])[0]-1).sign() == 0
    print("Both local splittings, reciprocal prices and dummy terms verified")


def endpoints(d, cross):
    for k in range(1 if cross else 2):
        ties = []
        for a, c in labels:
            for outcomes in product(labels, repeat=4):
                gap = s
                for (i, j), (b, v) in zip(labels, outcomes):
                    if i == j == 0:
                        gap -= d["K0" if k else "K"][idx(a, c, b, v)]
                    if a == i:
                        if v == j:
                            gap -= d["fb" if k else "f"][idx(a, j, b^i, c^j)]
                        else:
                            gap -= d["z1" if k else "z"][0]
                    if c == j:
                        if b == i:
                            gap -= d["fb" if k or cross else "f"][idx(c, i, v^j, a^i)]
                        else:
                            gap -= d["z1" if k or cross else "z"][0]
                if gap.sign() == 0:
                    ties.append((a, c, outcomes))
                else:
                    assert (gap-eta).sign() >= 0, (k, a, c, outcomes, gap.c)
        assert ties == [(0, 0, ((0, 0), (1, 1), (1, 1), e)) for e in labels]
        print("1024 endpoint assignments verified, four ties")


def mixed(d):
    ties = []
    for a, b, k in product(range(8), range(8), bits):
        A, C, U = a >> 2, a >> 1 & 1, a & 1
        B, D, V = b >> 2, b >> 1 & 1, b & 1
        gap = M + (1-2*C)*d["P"][idx(A, C^U, k, D^(k&C))]
        gap += (1-2*D)*(d["Q"][2*B+(D^V)] + d["n0"][2*B+k])
        if B == 0:
            gap -= d["e"][idx(A, C, V, U)] if not D else (1-2*C)*d["y"][1-V]
        if A == C == 0:
            gap -= d["eb"][idx(B, D, U, V)]+d["y0"][idx(B, D, U, k)]
        if U == V == 0:
            gap -= d["R"][idx(A, C, B, D)]
        if gap.sign() == 0:
            ties.append((a, b, k))
        else:
            assert (gap-eta).sign() >= 0, (a, b, k, gap.c)
    assert ties == [(0, 0, 0), (1, 3, 0), (2, 2, 0), (3, 1, 0),
                    (4, 4, 1), (7, 7, 1)]
    print("128 mixed comparisons verified, six ties")


if __name__ == "__main__":
    for cross in (False, True):
        d = prices(cross)
        print("Different sides" if cross else "Same side")
        local(d, cross)
        endpoints(d, cross)
        mixed(d)
