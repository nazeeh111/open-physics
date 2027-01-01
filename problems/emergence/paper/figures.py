"""Rebuild the article's monochrome vector graphics from the experiment records."""
from pathlib import Path
import csv, json, sys, math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import ticker
sys.path.insert(0,'src')
from ledger import trial, verify
out = Path("paper/figures")
out.mkdir(parents=True,exist_ok=True)
plt.rcParams.update({
    'font.family':'serif', 'font.serif':['DejaVu Serif'], 'font.size':8.5,
    'mathtext.fontset':'dejavuserif','pdf.fonttype':42,'ps.fonttype':42,
    'axes.spines.right':False,'axes.spines.top':False,'axes.linewidth':.55,
    'axes.titlesize':9,'axes.titlepad':6,'axes.labelpad':2,
    'xtick.major.width':.5,'ytick.major.width':.5,
    'xtick.major.size':2.8,'ytick.major.size':2.8,'legend.frameon':False,
    'xtick.labelsize':7.8,'ytick.labelsize':7.8,
    'legend.fontsize':7.2,'legend.handletextpad':.55,'legend.borderpad':.15,
    'legend.labelspacing':.28,'lines.linewidth':1.,'lines.markersize':3.4,
    'axes.prop_cycle':matplotlib.cycler(color=['black','.38','.6','.15'])
})
def data(i):
    p=next(Path('runs').glob(f'{i:02d}-*/receipt.json')).parent
    return p,verify(p.name,True)
def rows(path):
    with path.open() as f:return list(csv.DictReader(f))
def new(h=2.56):
    return plt.subplots(1,2,figsize=(6.24,h),layout='constrained',gridspec_kw={'wspace':.09})
def done(fig,name):
    fig.savefig(out/(name+'.pdf'),metadata={'Creator':'Matplotlib','CreationDate':None,'ModDate':None})
    plt.close(fig)
