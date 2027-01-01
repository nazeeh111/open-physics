"""Trial 48. Correct two physical readouts, preserving the frozen event scores."""
import json,math
import numpy as np
import even
def switches(count,T,boundary,d):
    return dict(positive_fraction=float(np.mean(count/T)),switch=float(np.mean((T-count)/T)),
           switch_second_moment=float(d*np.mean(boundary**2)),
           switch_rms=math.sqrt(float(d*np.mean(boundary**2))))
def score():
    y=even.score()
    if y['stops']:raise ValueError('Review first-failure handling before scoring an interrupted trajectory.')
    r=even.trial(even.name);p=even.verify(even.name,True)
    for j,(rec,c) in enumerate(zip(y['cells'],p['cells'])):
        a=even.loadcell(p,r,j)
        v=switches(a['meta'][:,1],c['T'],a['boundary'][:,0],c['d'])
        assert abs(rec['switch']-v['positive_fraction'])<5.e-15
        assert abs(rec['switch_rms']-v['switch_second_moment'])<5.e-12
        rec.update(v)
    y['readout_note']='The original switch field gave the positive fraction. The switch here is the end of the initial nonpositive part. Scaled RMS and scaled second moment are distinct. All recorded event scores are unchanged.'
    return y
if __name__=='__main__':print(json.dumps(score(),indent=2))
