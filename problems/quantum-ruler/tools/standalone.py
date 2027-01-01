"""Produce a local, dependency-free atlas for a release."""
from base64 import b64encode
from pathlib import Path
import argparse
from html import escape

ROOT=Path(__file__).resolve().parents[1]/"atlas"


def render():
    html=(ROOT/"index.html").read_text()
    css=(ROOT/"style.css").read_text()
    for p in sorted((ROOT/"fonts").glob("*.ttf")):
        encoded=b64encode(p.read_bytes()).decode("ascii")
        css=css.replace("fonts/"+p.name,"data:font/ttf;base64,"+encoded)
    html=html.replace('<link rel="stylesheet" href="style.css">','<style>\n'+css+'\n</style>')
    for name in ("records.js","app.js"):
        js=(ROOT/name).read_text()
        if "</script" in js.lower():
            raise ValueError("unexpected closing tag")
        html=html.replace('<script src="'+name+'"></script>','<script>\n'+js+'</script>')
    for name in ("OFL.txt","LICENSE.md"):
        txt=(ROOT/"fonts"/name).read_text()
        html=html.replace('</body>','<template data-license="'+name+'"><pre>'+escape(txt)+'</pre></template>\n</body>')
    if ('src="' in html or "fonts/PublicSans-" in html or
            html.count("data:font/ttf;base64,")!=2 or 'const RECORDS=' not in html):
        raise ValueError("incomplete atlas")
    return html


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path,nargs="?",default=ROOT.parent/"dist"/"Quantum-Ruler.html")
    target=ap.parse_args().output
    html=render()
    target.parent.mkdir(exist_ok=True,parents=True)
    target.write_text(html,encoding="utf8")
    print(target,target.stat().st_size)
