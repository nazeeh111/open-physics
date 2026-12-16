# Building the manuscripts

Each new preprint uses the standard AMS article class and a bibliography in the same source. The [source archives](arxiv/) each contain one top-level TeX file. There are no external figures, shell commands, bibliography databases or custom classes to supply. The adjacent PDFs were compiled from the sources extracted from those archives. Nothing here has been submitted to arXiv.

## Reproduce

Use Python 3.10 or newer and pdfLaTeX with the standard AMS, Latin Modern, microtype and hyperref packages. Run from this directory.

```sh
python3 build.py
python3 build.py --match ward-gap
```

The first command verifies each archived source against the working tree, compiles three times in a new directory with shell escape disabled and checks the final log. An optional paper stem restricts the selection. The second command also compares the rebuilt PDF byte for byte with the committed PDF. Exact output depends on the engine, fonts and package versions. These builds used pdfTeX 1.40.29 from TeX Live 2026. The source packages are for the standard [arXiv TeX workflow](https://info.arxiv.org/help/submit_tex.html). The server uses its [own TeX Live versions](https://info.arxiv.org/help/faq/texlive.html).

Use `python3 build.py --write NAME` to regenerate an archive and PDF after a source change. For visual review, render the new PDF and inspect each page. The source package should contain only the TeX file. The separate checks, Lean package and older manuscripts remain in this repository.

The earlier December 2–3 papers use their original independent build instructions in the [investigation](../earlier-investigation.md). The archive builder selects only the new `amsart` sources.
