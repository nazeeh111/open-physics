"""Draw the five-page reading guide, using the manuscript's cost model.

Python 3.11+, ReportLab 4.4.10. Use --write to regenerate, --match for bytes.
"""

import argparse
import hashlib
import itertools
from fractions import Fraction
from io import BytesIO
from math import log2
from pathlib import Path

from cost import Model, benchmark, require
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

FILE = Path(__file__).resolve().parents[1] / "paper" / "guide.pdf"
INK, TEAL, HINT, LINE = "#132f48", "#00625e", "#445E70", "#b9cbd1"
AMBER, MIST, PALE = "#a43e20", "#e6f4f0", "#f1f6f8"
S, B, R, I = "Vera", "VeraBold", "Times-Roman", "Times-Italic"
W, H = 612, 792
LEFT, RIGHT = 51, W - 51
SPAN = RIGHT - LEFT


def put(x, y, msg, sz=11, font=S, color=INK, align="left", cap=None):
    msg = str(msg)
    if font in (S, B):
        glyphs = pdfmetrics.getFont(font).face.charWidths
        require(all(ord(c) in glyphs for c in msg), ("missing glyph", msg))
    width = pdfmetrics.stringWidth(msg, font, sz)
    x -= width * {"left": 0, "center": 0.5, "right": 1}[align]
    require(
        x >= LEFT - 2 and x + width <= RIGHT + 2 and 15 < y <= H - 15,
        ("overflow", msg, x, width),
    )
    if cap is not None:
        require(width <= cap, ("line too long", msg, width, cap))
    page.setFont(font, sz)
    page.setFillColor(HexColor(color))
    page.drawString(x, H - y, msg)
    return x + width


def line(x, y, u, v, weight=0.7, color=LINE):
    page.setLineWidth(weight)
    page.setStrokeColor(HexColor(color))
    page.line(x, H - y, u, H - v)


def box(x, y, w, h, color=PALE):
    page.setFillColor(HexColor(color))
    page.rect(x, H - y - h, w, h, stroke=0, fill=1)


def dot(x, y, r, color):
    page.setFillColor(HexColor(color))
    page.circle(x, H - y, r, stroke=0, fill=1)


def paragraph(y, text, x=LEFT, width=SPAN, sz=14, step=18.5, font=R, col=INK, stop=733):
    row = ""
    for word in text.split() + [None]:
        test = (row + " " + str(word)).strip()
        if word is None or pdfmetrics.stringWidth(test, font, sz) > width:
            require(row and y <= stop, ("paragraph overflow", row, y, stop))
            put(x, y, row, sz, font, col, cap=width + 0.1)
            row = word
            y += step
        else:
            row = test
    return y


def section(y, msg):
    put(LEFT, y, msg, 15.5, B)


def begin(number, rubric, title, ref):
    put(LEFT, 38, "QUANTUM CHARGING     /     READER’S GUIDE", 8.7, B, TEAL)
    put(RIGHT, 38, rubric.upper(), 8.7, B, HINT, "right")
    line(LEFT, 49, RIGHT, 49, 1.2, INK)
    for j, msg in enumerate(title):
        put(LEFT, 92 + 33 * j, msg, 25.2, B, cap=SPAN)
    line(LEFT, 749, RIGHT, 749)
    put(LEFT, 767, ref, 8.2, S, HINT)
    put(RIGHT, 767, f"{number:02d}   /   05", 8.5, B, INK, "right")


def done():
    page.showPage()


def first():
    begin(
        1,
        "The answer",
        ["How much entanglement", "does a fast battery need?"],
        "Full proof   /   Sections 1–3 and 7–10",
    )
    paragraph(
        157,
        "Start a battery at its lowest energy. Draw a line between it and the auxiliary system used to charge it. How much entanglement must cross that line before the drive starts?",
        sz=14.6,
        step=19,
        stop=198,
    )
    section(233, "One battery, four targets")
    paragraph(
        257,
        "Take 32 driven edges and 2,016 spins in Mathew’s model. The benchmark battery has interactions that all commute. Both batteries use the same drive and the same maximum total interaction strength at a spin.",
        stop=296,
    )
    put(LEFT, 330, "INITIAL STATE OR TARGET", 8.4, B, HINT)
    put(245, 330, "SHARE OF THE BEST PEAK", 8.4, B, HINT)
    put(RIGHT, 330, "MINIMUM BITS", 8.4, B, HINT, "right")
    line(LEFT, 340, RIGHT, 340)
    model = Model([1] * 32)
    for j, (name, w, tag, col) in enumerate(
        [
            ("Best uncorrelated start", model.floor, "6.25%", HINT),
            ("Match the commuting model", benchmark(32), "25%", AMBER),
            ("Double that benchmark", 0.5, "50%", TEAL),
            ("Full joint peak", 1, "100%", INK),
        ]
    ):
        y = 369 + 42 * j
        put(LEFT, y, name, 10.4, B if j in (0, 3) else S, INK, cap=182)
        box(245, y - 8, 141, 7, "#e4ecee")
        box(245, y - 8, 141 * float(w), 7, col)
        put(451, y, tag, 10.3, B, col, "right")
        bits = model.at(w).upper
        put(
            RIGHT,
            y,
            f"{bits:.3f}" if j in (1, 2) else f"{bits:g}",
            12.3,
            B,
            col,
            "right",
        )
    line(LEFT, 516, RIGHT, 516)
    paragraph(
        536,
        "Bits here measure relative entropy of entanglement. A shared Bell pair has one bit. For mixed states this number need not equal the cost of preparing the state.",
        sz=10,
        step=14.5,
        font=S,
        col=HINT,
        stop=568,
    )
    section(606, "Can the charger make up the difference?")
    paragraph(
        632,
        "With this drive, no. A product start falls short even with arbitrary entanglement inside each side. Sharing a random instruction sheet does no better. The best product input reaches the full peak only in the smallest case considered, with two driven edges.",
        stop=688,
    )
    paragraph(
        710,
        "Change the drive, and the answer changes. Page 4 gives the precise conditions.",
        font=I,
        sz=13.5,
        stop=731,
    )
    done()


def paired():
    begin(
        2,
        "The mechanism",
        ["Why six edges act like", "three coin flips"],
        "Full proof   /   Sections 2–3 and 5, Appendices B and L",
    )
    paragraph(
        157,
        "For each driven edge the algebra gives a joint measurement with outcomes +1 and −1. All six measurements can be read together. Square the average of the six signs, then take its expectation. That number is the fraction of maximum peak power.",
        stop=201,
    )
    section(237, "The strongest product input synchronizes pairs")
    paragraph(
        262,
        "An optimal product state makes the two signs within each pair agree. The three pairs behave like independent fair coins. Here are two of the eight possible outcomes.",
        stop=290,
    )
    put(LEFT, 317, "PAIR SIGNS", 8.7, B, HINT)
    put(334, 317, "AVERAGE", 8.7, B, HINT, "center")
    put(433, 317, "SQUARE", 8.7, B, HINT, "center")
    put(RIGHT, 317, "CASES", 8.7, B, HINT, "right")
    for j in range(2):
        y = 349 + 46 * j
        for k in range(3):
            x = LEFT + k * 76 + 14
            neg = j == 1 and k == 2
            col = AMBER if neg else TEAL
            line(x, y, x + 29, y, 2, col)
            for dx in [0, 29]:
                dot(x + dx, y, 12.2, col)
                put(x + dx, y + 4.4, "−" if neg else "+", 13.5, B, "#ffffff", "center")
        put(334, y + 4, "1" if not j else "1/3", 12.8, B, INK, "center")
        put(433, y + 4, "1" if not j else "1/9", 12.8, B, INK, "center")
        put(RIGHT, y + 4, "2 of 8" if not j else "6 of 8", 11.5, S, INK, "right")
    line(LEFT, 420, RIGHT, 420)
    paragraph(
        439,
        "Reversing every sign leaves the square unchanged. The second row also includes the other choices of dissenting pair.",
        sz=10.1,
        step=14.5,
        font=S,
        col=HINT,
        stop=457,
    )
    paragraph(
        489,
        "The mean square is 1/4 + (3/4)(1/9) = 1/3. The proof bounds every product input by this same number using the matrix of two-sign correlations on each side.",
        stop=512,
    )
    section(552, "What it costs to favor agreement")
    paragraph(
        577,
        "For a seven-ninths peak, raise the probability of the first row from one quarter to three quarters. The quantum construction conditions on the joint signs and changes their weights. The least relative entropy is exactly the cost of that change in a classical coin.",
        stop=619,
    )
    model = Model([1] * 6)
    target = Fraction(7, 9)
    er = model.at(target).upper
    require(abs(er - log2(3) / 2) < 1e-12, "six-edge price")
    pure, formation = model.exact_six(target)
    require(abs(pure - formation) < 1e-10, "chord of the formation price")
    box(LEFT, 640, SPAN, 44, MIST)
    expression = [
        ("¾ log", 14, 0),
        ("2", 9, 3),
        (" 3  +  ¼ log", 14, 0),
        ("2", 9, 3),
        (f" (1/3)  =  {er:.4f} bits", 14, 0),
    ]
    start = (
        W - sum(pdfmetrics.stringWidth(chunk, B, size) for chunk, size, _ in expression)
    ) / 2
    for chunk, size, offset in expression:
        start = put(start, 667 + offset, chunk, size, B, TEAL)
    paragraph(
        707,
        f"A pure initial state needs {pure:.4f} bits for the same peak. Shared classical randomness alone cannot produce the change in the joint signs.",
        sz=12.9,
        step=16.5,
        font=I,
        stop=730,
    )
    done()


def scaling():
    begin(
        3,
        "The scale",
        ["A growing advantage can use", "a vanishing cost per edge"],
        "Full proof   /   Theorems 3.1 and 4.1, Corollary 4.3 and Section 5",
    )
    paragraph(
        157,
        "Let m count driven edges. With the same site load and drive strength, the best commuting battery reaches just √(2/m) of the joint peak. As m grows, matching that benchmark becomes a smaller target.",
        stop=197,
        font=S,
        sz=10.9,
        step=16,
    )
    section(234, "Minimum relative entropy in bits")
    left, right, top, bottom = 85, 435, 265, 485

    def x(n):
        return left + (log2(n) - 4) * (right - left) / 6

    def y(n):
        return bottom - (log2(n) + 1) * (bottom - top) / 10

    for j in (-1, 1, 3, 5, 7, 9):
        v = y(2.0**j)
        line(left, v, right, v)
        put(left - 8, v + 3.5, f"{2.0**j:g}", 9.4, S, HINT, "right")
    data = []
    for j in range(4, 11):
        m = 2**j
        model = Model([1] * m)
        full = model.at(1).upper
        half = model.at(0.5).upper
        bench = model.at(benchmark(m)).upper
        data.append((m, full, half, bench))
        put(x(m), bottom + 17, str(m), 9.7, S, INK, "center")
    for k, (name, col) in enumerate(
        [("Full peak", INK), ("Half peak", TEAL), ("Commuting", AMBER)], 1
    ):
        pts = [(x(row[0]), y(row[k])) for row in data]
        if k == 3:
            page.setDash(5, 2.5)
        for (x1, y1), (x2, y2) in itertools.pairwise(pts):
            line(x1, y1, x2, y2, 2.2, col)
        page.setDash()
        for x1, y1 in pts:
            dot(x1, y1, 3.35, col)
        end = pts[-1][1]
        put(right + 13, end + 1, name, 10.1, B, col)
        put(right + 13, end + 14, f"{data[-1][k]:.2f} bits", 9.5, S, HINT)
    put((left + right) / 2, bottom + 37, "Driven edges m", 10.1, B, INK, "center")
    paragraph(
        548,
        "Each step right doubles the number of driven edges. Each horizontal grid interval represents four times the entanglement. Dots are finite optima, joined for readability.",
        font=S,
        col=HINT,
        sz=9.8,
        step=14.4,
        stop=580,
    )
    section(611, "When does the cost become extensive?")
    paragraph(
        635,
        "For a fixed fraction of full power, the cost grows linearly with m. To match the commuting model, it grows as the square root of m. Even a speedup by a factor of m to the one-quarter power costs only order m to the three-quarter power.",
        sz=13.4,
        step=17.7,
        stop=675,
    )
    paragraph(
        702,
        "Here the physical spin count is m(2m - 1), so a linear cost in driven edges grows only as the square root of the spin count.",
        font=I,
        sz=13.3,
        step=17.5,
        stop=724,
    )
    done()


def drive():
    begin(
        4,
        "Beyond one model",
        ["The drive determines what", "has to be shared in advance"],
        "Full proof   /   Theorems 7.1, 8.1 and 9.5, Appendices D, K and M",
    )
    paragraph(
        157,
        "Now allow any qubit battery. An interaction involves at most k battery sites. A static charging term can act on one battery site and any part of the auxiliary. Optimize over these systems, keeping the site load and the norm of the whole drive fixed.",
        stop=197,
    )
    section(241, "To get power of order √k")
    put(LEFT, 275, "DRIVE AND TIME ALLOWED", 8.6, B, HINT)
    put(RIGHT, 275, "INITIAL ENTANGLEMENT", 8.6, B, HINT, "right")
    for j, (label, sub, amount, color) in enumerate(
        [
            (
                "Two distinct drive energies",
                "Peak over any waiting time",
                "Order k bits",
                INK,
            ),
            (
                "Arbitrary drive spectrum",
                "Peak or average in a fixed positive time window",
                "Order log k bits",
                TEAL,
            ),
            (
                "Arbitrary spectrum, more time",
                "Peak by a sufficiently long multiple of log k",
                "Zero bits suffice",
                AMBER,
            ),
        ]
    ):
        y = 286 + 61 * j
        line(LEFT, y, RIGHT, y)
        put(LEFT, y + 22, label, 11.8, B, INK)
        put(LEFT, y + 39, sub, 9.9, S, HINT)
        put(RIGHT, y + 29, amount, 13.2, B, color, "right")
    line(LEFT, 469, RIGHT, 469)
    paragraph(
        491,
        "Time is measured in inverse drive strength. A peak is the fastest instant. Average power counts all elapsed time, including any transfer. Page 5 explains how to sustain high average power.",
        font=S,
        sz=9.7,
        step=14.5,
        col=HINT,
        stop=524,
    )
    section(557, "Where did the entanglement come from?")
    paragraph(
        583,
        "One construction starts with both halves of an entangled register inside the battery. A clock moves one half to the auxiliary, one qubit at a time. The pulse can then use the shared register to make many transition amplitudes add with the same sign.",
        stop=624,
    )
    paragraph(
        648,
        "This changes the permitted drive. It does not speed up Mathew’s fixed matching drive.",
        sz=12.9,
        font=I,
        stop=667,
    )
    line(LEFT, 674, RIGHT, 674)
    put(LEFT, 694, "READ THE PROOFS", 8.6, B, TEAL)
    paragraph(
        711,
        "The manuscript credits Mathew’s question and two earlier EDGE drafts on the product and full-power endpoints. The audit checks the original note line by line.",
        font=S,
        sz=9.6,
        step=13.6,
        col=HINT,
        stop=731,
    )
    done()


def sustained():
    begin(
        5,
        "Peak versus average",
        ["A high peak can be brief.", "Can it pay for the wait?"],
        "Full proof   /   Section 9 and Appendices D, K, N and O",
    )
    paragraph(
        157,
        "Yes, if the battery and drive can be designed together. Both protocols below begin with the battery and auxiliary independent. The clock and the transfer count toward elapsed time.",
        stop=196,
    )
    section(229, "A pulse at the end")
    paragraph(
        254,
        "An internal clock moves a small quantum register across the cut. The drive acts most strongly as the clock arrives. The peak can reach the full square-root scale in a time that grows only logarithmically with k.",
        stop=298,
    )
    section(337, "One transfer, many pulses")
    paragraph(
        364,
        "In a second design, the spins form rows and columns. The ground state combines patterns with at most one marked spin in each row and column. The rows share a register, so one transfer serves a sequence of pulses.",
        stop=403,
    )
    box(LEFT, 430, SPAN, 99, PALE)
    put(LEFT + 15, 451, "INITIAL TRANSFER", 8.9, B, HINT)
    put(258, 451, "PULSES ON SUCCESSIVE ROWS", 8.9, B, HINT)
    box(LEFT + 15, 464, 178, 13, INK)
    for j in range(10):
        box(258 + 29 * j, 464, 25, 13, TEAL)
    put(LEFT + 15, 497, "Order k shared bits", 10.5, B, INK)
    put(258, 497, "Order k pulses, mean gain of order √k", 10.5, B, TEAL)
    put(
        LEFT + 15,
        516,
        "Schematic sequence. Both stages are part of one static charging protocol.",
        9.2,
        S,
        HINT,
    )
    paragraph(
        553,
        "The whole run takes order k time. The total gain grows as k times the square root of k, so even after counting the transfer the average power grows as the square root of k. The shortest time needed for that average remains open.",
        stop=593,
    )
    line(LEFT, 624, RIGHT, 624)
    put(LEFT, 647, "WHY THE BATTERY DESIGN MATTERS", 9.8, B, TEAL)
    paragraph(
        674,
        "Simply taking many independent copies of the small battery in Appendix D gives a lower ceiling on average power. Even with a common auxiliary, a product start loses a logarithmic factor. The shared register changes which battery interactions are possible.",
        width=SPAN,
        sz=13.3,
        step=17,
        stop=730,
    )
    done()


def draw():
    global page
    pdfmetrics.registerFont(TTFont(S, "Vera.ttf"))
    pdfmetrics.registerFont(TTFont(B, "VeraBd.ttf"))
    data = BytesIO()
    page = Canvas(data, pagesize=(W, H), invariant=1, pageCompression=1)
    page.setTitle("How much entanglement does a fast battery need?")
    page.setAuthor("Research manuscript | Reader’s guide")
    for fn in (first, paired, scaling, drive, sustained):
        fn()
    page.save()
    return data.getvalue()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--match", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = draw()
    if args.match:
        require(data == FILE.read_bytes(), "Guide PDF byte mismatch")
    if args.write:
        FILE.write_bytes(data)
    print(hashlib.sha256(data).hexdigest(), FILE.name)
