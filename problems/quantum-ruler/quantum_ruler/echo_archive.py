"""Verify the Penn MQC example without executing its acquisition software.

This parser is intentionally restricted to one hash-pinned, little-endian
MATLAB 5 file. Only integer counters and experiment identifiers are read.
"""
from hashlib import sha256
from pathlib import Path
from struct import unpack_from
import zlib

from .echo import OBS


def _tag(a,i):
    code,n=unpack_from("<II",a,i)
    if code>>16:
        return code&65535,a[i+4:i+4+(code>>16)],i+8
    return code,a[i+8:i+8+n],i+8+((n+7)//8)*8


def _matrix(b):
    _,flags,i=_tag(b,0)
    _,dims,i=_tag(b,i)
    _,name,i=_tag(b,i)
    shape=unpack_from("<"+"i"*(len(dims)//4),dims)
    return flags[0],shape,name,b[i:]


def _read(payload):
    idx=128
    arrays={}
    while idx<len(payload):
        tag,n=unpack_from("<II",payload,idx)
        if tag!=15:
            raise ValueError("expected compressed matrices")
        block=zlib.decompress(payload[idx+8:idx+8+n])
        code,b,_=_tag(block,0)
        kind,shape,name,rest=_matrix(b)
        if code!=14 or name in arrays:
            raise ValueError("ambiguous MAT matrix")
        arrays[name]=(kind,shape,rest)
        idx+=8+n
    return arrays


def _cells(entry):
    kind,shape,rest=entry
    if kind!=1 or shape[0]!=1:
        raise ValueError("expected a row cell array")
    i=0
    for _ in range(shape[1]):
        code,b,i=_tag(rest,i)
        if code!=14:
            raise ValueError("expected nested matrix")
        k,s,_,v=_matrix(b)
        yield k,s,v


def _struct(entry):
    kind,shape,rest=entry
    if kind!=2 or shape!=(1,1):
        raise ValueError("expected metadata structure")
    _,width,i=_tag(rest,0)
    _,names,i=_tag(rest,i)
    n=unpack_from("<i",width)[0]
    keys=[names[k:k+n].rstrip(b"\0") for k in range(0,len(names),n)]
    return dict(zip(keys,_cells((1,(1,len(keys)),rest[i:])),strict=True))


def _scalar(entry):
    return _tag(entry[2],0)[1]


def reconstruct(folder):
    """Compare acquisition order and all 81 segment counts with the ledger."""
    import numpy as np
    raw=(Path(folder)/OBS["readout"]).read_bytes()
    if sha256(raw).hexdigest()!=OBS["sha256"]:
        raise ValueError("unexpected MQC archive bytes")
    fields=_read(raw)
    info=_struct(fields[b"extraInfo"])
    scan=_struct(info[b"var"])
    steps=[int.from_bytes(_scalar(x),"little") for x in _cells(scan[b"values"])]
    lines=OBS["lines"]
    columns=[_scalar(x).decode("ascii") for x in _cells(fields[b"columnNames"])]
    if (_scalar(info[b"readout_calibration"])!=b"\x01" or _scalar(info[b"randomize"])!=b"\0"
        or _scalar(scan[b"name"])!=b"Z Gate Repeats" or steps!=lines[2:]
        or columns!=OBS["counter_lines"] or _scalar(info[b"experiment_name"])!=b"MQC_L1_C0"):
        raise ValueError("counter metadata disagrees with ledger")
    counts=[]
    histograms=[]
    repeats=OBS["repetitions_by_sweep"]
    if (int.from_bytes(_scalar(fields[b"nSweeps"]),"little")!=len(repeats) or
            int.from_bytes(_scalar(info[b"repetitions"]),"little")!=sum(repeats)):
        raise ValueError("repeat count mismatch")
    for (kind,dims,rest),n in zip(_cells(fields[b"data"]),repeats,strict=True):
        code,payload,_=_tag(rest,0)
        if kind!=6 or code!=5 or dims!=(len(lines)*n,2):
            raise ValueError("acquisition shape changed")
        counters=np.frombuffer(payload,dtype="<i4").reshape(dims,order="F")
        gaps=np.diff(counters,axis=0)
        # The two calibration lines share code 1. Subsequent codes run 2..26.
        if not np.array_equal(gaps[:,1],np.maximum(1,np.arange(len(gaps))%len(lines))):
            raise ValueError("line ID mismatch")
        obs=gaps[:,0]
        if obs.min()<0:
            raise ValueError("counter rollover")
        histograms.append(np.bincount(obs).tolist())
        # Last exposure in each segment is absent. The placeholder keeps
        # acquisition order and never increases the recorded exposure time.
        totals=np.append(obs,0).reshape(n,len(lines)).sum(axis=0)
        counts.append(totals.tolist())
    if counts!=OBS["photons_by_sweep"]:
        raise ValueError("counter totals disagree with the published ledger")
    return dict(file_sha256=OBS["sha256"],photon_histograms=histograms,
                line_labels_checked=sum(map(sum,histograms)),photons_by_sweep=counts)
