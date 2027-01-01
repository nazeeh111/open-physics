"""Calibrate the endpoint example and the diffuse two-interval law."""

from certify import Box, F, bracket, check, log, records


def calibration(t):
    const = t * log(t) - (t + 1) * log(t + 1)
    b = bracket(lambda u: (t + 1) * log(u) - t * log(1 + u) + const,
                t + 1, 8 * (t + 1), 86)
    d = 2 / (1 + b)
    r = 2 * (t + b + 1) / ((t + 1) * (b + 1))
    ratio = d / r
    check(F(1, 9) < ratio.lo <= ratio.hi < F(1, 2), "site separation")

    def endpoint(v):
        return (t * t * log(1 + v * v * d * d / 4) + t * log(1 + v * v)) / 2 - 1

    def at_root(v):
        u = 1 - d / 2
        return t * t * log(u * u + v * v * d * d / 4) / 2 + t * log(v) - 1

    e = bracket(endpoint, 0, 2, 62)
    a = bracket(at_root, F(1, 2), 4, 62)
    check((d * e).hi < 1 and (d * a).hi < 1, "height cap")
    check((r - d).lo > 0 and r.hi < 2, "peak position")
    check((e * e * t).lo > 1 and (e * e * t).hi < 3, "endpoint scale")
    check(a.lo > 1 and a.hi < 2, "root scale")
    return {
        "t": t,
        "degree": t * (t + 1),
        "B": b.rounded(6),
        "radius": r.rounded(9),
        "site_ratio": ratio.rounded(6),
        "endpoint_ratio": (e * ratio).rounded(6),
        "root_ratio": (a * ratio).rounded(6),
    }


def gap_table(rows):
    lines = [r"\begin{tabular}{r r r r r r}", r"\toprule",
             r"$t$ & $n$ & $B$ & $d_0/R$ & $r_e/R$ & $H_{a}/R$ \\",
             r"\midrule"]
    for r in rows:
        a = [str(r[k]) for k in ("t", "degree", "B", "site_ratio",
                                 "endpoint_ratio", "root_ratio")]
        lines.append(" & ".join(a) + r" \\")
    return "\n".join(lines + [r"\bottomrule", r"\end{tabular}"])


def diffuse():
    delta = F(1, 100)

    def primitive(t):
        return 2 * t * log(t) + (1 - t) * log(1 - t) - (1 + t) * log(1 + t)

    a = bracket(lambda u: primitive(u + delta) - primitive(u - delta),
                F(68, 100), F(74, 100), 92)
    left, right = a - delta, a + delta

    def g(t):
        return t * (log(abs(t)) - 1)

    def potential(x):
        # Mean of log|x-t|. The normalizing constants cancel in differences.
        return (g(x - left) - g(x - right) + g(x + right) - g(x + left)) / (4 * delta)

    center = potential(0)
    at_end = potential(1) - center
    check(at_end.lo < 0 < at_end.hi and at_end.hi - at_end.lo < F(1, 10**20),
          "agreement of the three maxima")
    xs = (list(range(0, 641, 20)) + list(range(645, 681, 5)) +
          list(range(681, 736)) + list(range(740, 761, 5)) +
          list(range(780, 1001, 20)))
    coords = []
    for x in xs:
        y = potential(F(x, 1000)) - center
        if 0 < x < 1000:
            check(y.hi < 0, "interior level")
        check(y.lo > -3, "plot range")
        coords.append((Box(F(x, 1000)).rounded(3), y.rounded(6)))
    line = []
    for j in range(0, len(coords), 4):
        line.append(" ".join("(" + x + "," + y + ")" for x, y in coords[j:j+4]))
    return a.rounded(12), coords, "\n".join(line)


def main():
    rows = [calibration(t) for t in (8, 32, 128, 512, 2048)]
    a, coords, chart = diffuse()
    data = {"endpoint": rows, "center": a, "log_curve": coords}
    tables = {
        "gap-table.tex": gap_table(rows),
        "curve-data.tex": (r"\def\curvepoints{" + "\n" + chart + "\n}\n" +
                           r"\def\centerpoint{" + a + "}\n" +
                           r"\def\sitepoint{" + rows[0]["site_ratio"] + "}\n" +
                           r"\def\gapradius{" + rows[0]["radius"] + "}"),
    }
    print("endpoint calibrations", len(rows), "through degree", rows[-1]["degree"])
    print("center", a, "right half of the log curve", len(coords), "points")
    records(__doc__, "examples.json", data, tables)


if __name__ == "__main__":
    main()
