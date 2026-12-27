"""Pack each trace column once. Lean checks the entire list against its original terms."""
from hashlib import sha256
import rectslots
from rectlibrary import name
from rectgram import require

HEADER="""set_option maxHeartbeats 80000000
set_option maxRecDepth 32000

noncomputable section
namespace CQC.Cover.Weyl.Rectangle.Scheme
open CQC.Cover.Packed CQC.Cover.Boxes
"""

def bank(dest,data):
    lines=[]
    count=0
    for t in rectslots.SLOTS:
        for pair,k in rectslots.unit(t):
            seq=data[name(pair)]
            size=len(seq)
            factor=sum(b << (224*i) for i,(a,b) in enumerate(seq))
            keys=sum(a << (224*i) for i,(a,b) in enumerate(seq))
            count+=size
            require(size and abs(k)<=192,'unit')
            for x,y in seq:
                require(0<=x<2**63 and abs(y)<2**23,'terms')
            lines.append(f'  ⟨{size}, {hex(factor)}, {hex(keys)}⟩')
    require(count==23496,'trace dimension')
    source='import CQC.PackedPatterns\n\n'+HEADER+'\ndef bank : List PackedRow := [\n'+',\n'.join(lines)+']\n\nend CQC.Cover.Weyl.Rectangle.Scheme\n'
    (dest/'CQC/RectBank.lean').write_text(source)
    print('RectBank',len(lines),count,len(source),sha256(source.encode()).hexdigest(),flush=True)

def coeffs():
    lines=[]
    for t in rectslots.SLOTS:
        for pair,k in rectslots.unit(t):
            lines.append(f'  {rectslots.at(t)}*({k})')
    require(len(lines)==130,'multiplier count')
    return 'def multipliers (n d : Fixed.Entries) (s : ℤ) : List ℤ := [\n'+',\n'.join(lines)+']\n'

def generate(dest,data):
    bank(dest,data)
    src='import CQC.RectBank\nimport CQC.RectSlotView\n\n'+HEADER
    src+='\n'+coeffs()+'\nend CQC.Cover.Weyl.Rectangle.Scheme\n'
    (dest/'CQC/RectMultipliers.lean').write_text(src)
