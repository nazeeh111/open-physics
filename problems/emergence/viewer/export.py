"""Rebuild the offline charts from the archived data."""
from pathlib import Path
import sys,json,csv
sys.path.insert(0,str(Path('src').resolve()))
import numpy as np
from ledger import verify,trial,sha
def small(x):
    if isinstance(x,dict):return {k:small(v) for k,v in x.items()}
    if isinstance(x,(list,np.ndarray)):return [small(v) for v in x]
    if isinstance(x,(np.integer,int)):return int(x)
    if isinstance(x,(np.floating,float)):return float(x)
    return x

if __name__=="__main__":
    data={}
    import readouts
    data.update(small(readouts.assemble()))
    payload=json.dumps(data,allow_nan=False,separators=(',',':'))
    print('embedded bytes',len(payload))
    Path('work').mkdir(exist_ok=True)
    Path('work/view.json').write_text(payload)
    base=Path('viewer')
    if (base/'index.html').exists():
        txt=(base/'index.html').read_text().replace('/*DATA*/',payload).replace('/*STYLE*/',(base/'style.css').read_text()).replace('/*CODE*/',(base/'app.js').read_text())
        Path('instrument.html').write_text(txt)
        print('rendered',sha('instrument.html'))
