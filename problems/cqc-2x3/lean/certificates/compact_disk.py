"""Coalesce only already generated consecutive files of a fresh address.

The text after the import lines is retained byte for byte. A group can only
depend on earlier groups and original imports. Each original declaration
keeps its own theorem and individual axiom report. File boundaries have no
mathematical role. Avoid grouping decoded trees, since the largest tapes
use a larger stack and can be shared by all other jobs.
"""
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from record_replay import require


def decompose(src):
    h=re.match(r"(?:import CQC\.\w+\n)+",src)
    require(h is not None,"missing imports")
    prefix,body=src[:h.end()],src[h.end():]
    deps=re.findall(r"^import CQC\.(\w+)$",prefix,re.M)
    require(deps and not re.search("^import ",body,re.M),"extra import")
    names=re.findall(r"^#print axioms (\S+)$",body,re.M)
    require(names and len(names)==len(set(names)),"expected reports")
    return deps,body,names


def allowance(s):
    if ".verify (by decide +kernel)" in s:
        return 7
    if "Visit.terminal " in s or "Contact.extend " in s:
        return 5
    if "Visit.use_leaf" in s:
        return 4 if any(p in s for p in ("(.moving ","(.near ","(.gain ","(.scaled ")) else 1
    return 2


def compact(i,files,limit=14):
    require(type(limit) is int and 7<=limit<=24,"limit")
    root=f"ProofDisk{i:04d}"
    original=list(files)
    require(original and original[-1][0]==root,"missing endpoint")
    all_names=set(dict(original))
    require(len(all_names)==len(original),"duplicate source")
    waiting=[]
    live={}
    load=0
    def step(group):
        require(group,"empty group")
        output=group[0][0]
        deps=[]
        texts=[]
        for name,src in group:
            require(name not in live,name)
            incoming,body,names=decompose(src)
            for d in incoming:
                require(d not in all_names or d in live,("not topological",name,d))
                key=live.get(d,d)
                if key!=output and key not in deps:
                    deps.append(key)
            live[name]=output
            texts.append(body)
        require(deps and output not in deps,output)
        text="".join("import CQC."+n+"\n" for n in deps)+"".join(texts)
        require(decompose(text)[1]=="".join(texts),"non-import change")
        return output,text
    for name,src in original:
        fixed=name==root or re.fullmatch(root+r"Part4\d{4}",name)
        n=allowance(src)
        if waiting and (fixed or load+n>limit):
            yield step(waiting)
            waiting=[]
            load=0
        if fixed:
            yield step([(name,src)])
        else:
            waiting.append((name,src))
            load+=n
    require(not waiting and set(live)==all_names and live[root]==root,"missing endpoint")
