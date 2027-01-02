"""Inline only local inputs into a file that can be opened without a server."""
from pathlib import Path
import argparse,base64,json,runpy
p=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output',type=Path,default=p/'Kelvin-Atlas.html')
args=parser.parse_args()
def read(f):return (p/f).read_text()
fonts=''
for f in sorted((p/'fonts').glob('*.woff2')):
    name='IBM Plex Mono' if 'Mono' in f.name else 'IBM Plex Sans'
    weight={'Regular':400,'Medium':500,'SemiBold':600}[f.name.split('-')[1]]
    b=base64.b64encode(f.read_bytes()).decode('ascii')
    fonts+="@font-face{font-family:'%s';font-weight:%d;font-display:swap;src:url(data:font/woff2;base64,%s) format('woff2')}\n"%(name,weight,b)
# Include the exact grid schedule that the C++ comparison used.
grid={}
for line in (p.parent/'results/grid.txt').read_text().splitlines():
    if line.startswith('node '):
        a=line.split()
        assert a[8:12]==['auxiliary','8','negative','8']
        grid[''.join(a[1:4])]=int(a[7])
assert len(grid)==129
frequency=read('frequency.js').replace('/*SHIFTS*/',json.dumps(grid,separators=(',',':')))
wheels=read('wheels.js').replace('/*WHEEL_DATA*/',read('wheels.json'))
clock=read('clock.js').replace('/*CLOCK_DATA*/',json.dumps(runpy.run_path(str(p/'clock.py'))['data'],separators=(',',':')))
s=read('template.html')
payload=json.loads(read('models.json'))
payload['S']['waves']+=json.loads(read('long.json'))
payload.update(json.loads(read('crossings.json')))
for k,v in [('STYLE',read('style.css')+'\n'+read('wheels.css')+'\n'+read('clock.css')),('FONTS',fonts),('STUDIO',read('raster.js')+read('studio.js')),('SEQUENCE',read('sequence.js')+'\n'+read('travelling.js')),('LAYER_DATA',read('layers.json')),('UI',frequency+'\n'+wheels+'\n'+clock+'\n'+read('ui.js')),('DATA',json.dumps(payload,separators=(',',':'))),('LICENSE',read('fonts/LICENSE.txt'))]:
    assert s.count('/*'+k+'*/')==1
    s=s.replace('/*'+k+'*/',v)
args.output.write_text(s)
