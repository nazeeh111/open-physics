"""Build the one-file GitHub Pages supplement locally. Does not deploy anything."""
import hashlib
import re
from verify import MODELS, ROOT, require


def render():
    html = (ROOT / "demo" / "index.html").read_text(encoding="utf8")
    base = "https://github.com/nazeeh111/open-physics"
    project = base+"/tree/main/problems/quantum-magnet"
    files = base+"/blob/main/problems/quantum-magnet/paper/"
    bundle = "https://raw.githubusercontent.com/nazeeh111/open-physics/main/problems/quantum-magnet/quantum-magnet.zip"
    anchors = re.findall(r'href="\.\./paper/([a-z]+)\.pdf"', html)
    require(set(anchors) == set(MODELS) and len(anchors) == len(MODELS)+1, "preprint links")
    require(all((ROOT/"paper"/(s+".pdf")).is_file() for s in anchors), "missing paper")
    public = html.replace('href="../paper/', 'href="'+files)
    intro = "Read the main proof</a>"
    require(public.count(intro) == 1, "introduction")
    public = public.replace(intro, intro+' · <a href="'+project+'">Open Physics</a> · '+
                            '<a href="'+bundle+'">Download study</a>')
    require(public.split("<script>")[-1] == html.split("<script>")[-1], "script or data drift")
    require(set(re.findall(r'href="([^"]+)"',public)) ==
            {project,bundle} | {files+s+".pdf" for s in MODELS}, "external links")
    require("default-src 'none'" in public and " src=" not in public, "embedded assets only")
    return public.encode("utf8")


if __name__ == "__main__":
    target = ROOT / "work" / "site" / "quantum-magnet" / "index.html"
    target.parent.mkdir(exist_ok=True, parents=True)
    data = render()
    target.write_bytes(data)
    require(data == target.read_bytes(), "save")
    print(target.relative_to(ROOT), len(data), hashlib.sha256(data).hexdigest())
