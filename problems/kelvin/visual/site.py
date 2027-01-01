"""Build the public page from the offline atlas. No login or deployment in this script."""
from pathlib import Path
from html import escape
from hashlib import sha256
from shutil import copyfile
import re
root=Path(__file__).resolve().parents[1]
out=root/'.scratch/atlas-site'
site='https://nazeeh111.github.io/open-physics/'
repo='https://github.com/nazeeh111/open-physics/tree/main/problems/kelvin'
cover='kelvin-atlas.png'
title='Kelvin Atlas · The geometry of the Weaire–Phelan foam'
summary='Explore eight equal-volume cells, waves that cross thousands of bubbles and the gap that remains in Kelvin’s least-area problem.'
props={'og:title':title,'og:type':'website','og:url':site,'og:description':summary,
       'og:image':site+cover,'og:image:width':1600,'og:image:height':840,
       'og:image:alt':'Eight separated Weaire–Phelan cells with twelve or fourteen walls each.',
       'og:site_name':'Open Physics'}
html=(root/'visual/Kelvin-Atlas.html').read_text()
meta='\n'.join(f'<meta property="{k}" content="{escape(str(v))}">' for k,v in props.items())
meta+=f'''
<link rel="canonical" href="{site}">
<meta name="description" content="{summary}">
<meta name="twitter:card" content="summary_large_image">
<meta name="twitter:image" content="{site}{cover}">
<meta name="twitter:title" content="{title}">
<meta name="twitter:description" content="{summary}">
<style>
.research-link{{color:var(--accent);font-weight:500;text-underline-offset:3px}}
.brand-link{{text-decoration:none;color:var(--ink)}}
.brand-link:hover{{background:none;color:var(--accent)}}
</style>'''
html=html.replace('</head>',meta+'\n</head>').replace('Kelvin Atlas · The geometry of foam',title)
html=html.replace('<div class="brand">',f'<a title="Research on GitHub" aria-label="Kelvin Atlas research on GitHub" class="brand brand-link" target="_blank" rel="noopener noreferrer" href="{repo}">')
html=html.replace('</svg>Kelvin Atlas</div>','</svg>Kelvin Atlas</a>')
link=f'<a class="research-link" target="_blank" rel="noopener noreferrer" href="{repo}">Paper, proofs and code on GitHub ↗</a>'
html=html.replace('<p class="note">On the canvas','<p>'+link+'</p><p class="note">On the canvas')
html=html.replace('The global optimum remains open.</p>', 'The global optimum remains open. '+link+'</p>')
assert html.count(repo)==3
assert not re.search(r'(?:src|action)="(?:https?:)?//',html)
out.mkdir(parents=True,exist_ok=True)
# A Pages checkout may also serve other projects from sibling directories.
owned={'index.html',cover,'.nojekyll'}
before={x.name for x in out.iterdir()}-owned
assert not out.is_symlink()
for name in owned:
    path=out/name
    assert not path.is_symlink() and (not path.exists() or path.is_file())
if (out/'.nojekyll').exists():
    assert (out/'.nojekyll').stat().st_size==0
(out/'index.html').write_text(html)
copyfile(root/'visual'/cover,out/cover)
(out/'.nojekyll').write_text('')
assert {x.name for x in out.iterdir()} == before|owned
for f in ['index.html',cover]:
    print(f,sha256((out/f).read_bytes()).hexdigest())
