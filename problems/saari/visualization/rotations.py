"""Two certified Newtonian rotations, with independent frame and force tests."""
import argparse
import importlib.util
import json
from math import cos, sin, tau, dist, fsum
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont
import matplotlib

HERE = Path(__file__).resolve().parent
FONTS = Path(matplotlib.get_data_path())/"fonts"/"ttf"
SPEC = importlib.util.spec_from_file_location(
    "sites", HERE.parent/"notes"/"restricted"/"sites.py")
cert = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(cert)
W, H, D, COUNT = 1000, 474, 2, 80
BG, TEXT, SLATE = "#0a2429", "#faf8ed", "#b6cac9"
TEAL, ORANGE, LINE = "#6ce7c0", "#ffb667", "#31545a"


def points(name, data):
    cert.certify(name, data)
    q = [(0., 0.), (float(data[0]), 0.)]
    q.extend(zip(map(float, data[1::2]), map(float, data[2::2])))
    masses = list(map(float, cert.examples()[name]))
    assert len(q) == len(masses)
    center = [fsum(m*p[j] for m, p in zip(masses, q))/fsum(masses)
              for j in (0, 1)]
    return (masses, [(x-center[0], y-center[1]) for x, y in q])


def rotate(m, P, n):
    a = n*tau/COUNT
    c, s = cos(a), sin(a)
    v = [(x*c-y*s, x*s+y*c) for x, y in P]
    # Independent floating-point test on every sample, including the row
    # recovered by torque in the rational proof.
    K = fsum(w*(x*x+y*y) for w, (x, y) in zip(m, v))
    U = fsum(m[i]*m[j]/dist(p, v[j])
             for i, p in enumerate(v) for j in range(i))
    assert abs(K-U) < 2e-14
    for i, p in enumerate(v):
        for j, other in enumerate(v):
            assert abs(dist(p, other)-dist(P[i], P[j])) < 3e-15
        for k in (0, 1):
            force = fsum(m[j]*(other[k]-p[k])/dist(p, other)**3
                         for j, other in enumerate(v) if j != i)
            assert abs(force+p[k]) < 2e-14
    return v


def frame(data, n):
    im = Image.new("RGB", (W*D, H*D), BG)
    pen = ImageDraw.Draw(im)

    def label(x, y, text, size, color=TEXT, face="DejaVuSans", anchor="ls"):
        font = ImageFont.truetype(str(FONTS/(face+".ttf")), size*D)
        bounds = pen.textbbox((x*D, y*D), text, font, anchor=anchor)
        assert 0 <= bounds[0] < bounds[2] < W*D and 0 <= bounds[1] < bounds[3] < H*D
        pen.text((x*D, y*D), text, font=font, fill=color, anchor=anchor)

    def line(p, q, ink, width=1.):
        pen.line(tuple(round(D*t) for t in (*p, *q)), ink, round(width*D))

    def disk(x, y, r, ink, outline=False):
        rect = tuple(round(D*v) for v in (x-r, y-r, x+r, y+r))
        pen.ellipse(rect, outline=ink, width=D) if outline else pen.ellipse(rect, fill=ink)

    line((500, 29), (500, 402), LINE)
    line((36, 416), (964, 416), LINE)
    for name, cx, title, count in [
        ("binary", 250, "Two leading masses", 7),
        ("primary", 750, "One dominant mass", 5),
    ]:
        m, P = data[name]
        Q = rotate(m, P, n)
        cy, scale = 248, 119
        limit = 2 if count == 7 else 1
        label(cx, 49, title, 34, face="STIXGeneral", anchor="ms")
        label(cx, 78, str(count)+" BODIES", 15, SLATE, "DejaVuSans-Bold", "ms")

        def loc(p):
            return cx+scale*p[0], cy-scale*p[1]

        # Show each visually distinct orbital radius once.
        tracks = []
        for x, y in P:
            r = scale*dist((x, y), (0., 0.))
            if r < 12 or any(abs(g-r) < 4 for g in tracks):
                continue
            disk(cx, cy, r, LINE, True)
            tracks.append(r)
        edges = ([(3, 4), (0, 5), (0, 6), (1, 5), (1, 6)]
                 if count == 7 else [(0, 2), (1, 3), (1, 4), (0, 3), (0, 4)])
        for i, j in edges:
            line(loc(Q[i]), loc(Q[j]), "#568285", 1.5)
        # Short trails indicate rotation direction. Analytic positions use
        # the same sign of time and scale for both panels.
        for i, (x, y) in enumerate(Q):
            if dist((0., 0.), (x, y))*scale < 18:
                continue
            prev = loc((x, y))
            for l in range(1, 16):
                a = l*.026
                now = loc((x*cos(a)+y*sin(a), y*cos(a)-x*sin(a)))
                ramp = (["#419e8a", "#337061", "#244d47"] if i < limit
                        else ["#c38550", "#936947", "#574738"])
                line(prev, now, ramp[(l-1)//5], 2.)
                prev = now
        for i, p in enumerate(Q):
            x, y = loc(p)
            assert abs(x-cx) < 150 and 97 < y < 400
            r = 11 if i < limit else 7
            disk(x, y, r+2, BG)
            disk(x, y, r, TEAL if i < limit else ORANGE)
            disk(x-r*.2, y-r*.2, r*.25, TEXT)
    label(36, 452, "One turn", 17, TEXT, "DejaVuSans-Bold")
    line((146, 446), (420, 446), LINE, 3)
    px = 146+274*n/COUNT
    line((146, 446), (px, 446), TEAL, 3)
    disk(px, 446, 4.5, TEAL)
    label(964, 452, "Same angular speed   /   All distances stay fixed",
          17, SLATE, "DejaVuSans", "rs")
    return im.resize((W, H), Image.Resampling.LANCZOS)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--sample", type=Path)
    args = parser.parse_args()
    rows = json.loads((Path(cert.__file__).parent/"sites.json").read_text())
    data = {name: points(name, r) for name, r in rows.items()}
    if args.sample:
        frame(data, 7).save(args.sample)
        return
    dest = HERE/"rotations.gif"
    def get(n):
        return frame(data, n).quantize(128, method=Image.Quantize.MEDIANCUT,
                                       dither=Image.Dither.NONE)
    if not args.check:
        frames = [get(n) for n in range(COUNT)]
        frames[0].save(dest, save_all=True, append_images=frames[1:],
                       duration=100, loop=0, optimize=False, disposal=1)
    with Image.open(dest) as gif:
        assert gif.size == (W, H) and gif.n_frames == COUNT and gif.info["loop"] == 0
        for n in range(COUNT):
            gif.seek(n)
            assert gif.info["duration"] == 100
            assert gif.convert("RGB").tobytes() == get(n).convert("RGB").tobytes(), n
    print("PASS force, virial, distances, RGB and duration on", COUNT, "frames")


if __name__ == "__main__":
    main()
