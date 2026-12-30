"""Regenerate the deterministic endpoint profiles used in the proof."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

b = 2
d = 2**b
p = d / (d + 1)
L = (d*b)**2
k = np.arange(L+1)
t = k[:,None]
H = np.minimum(p**(-k), d*d)
H[-1] = 1
a = np.where(t <= k, p**(k-t)*H, 0)
w = (1-p)/H
w[-1] = 1
assert np.max(abs(a @ w - 1)) < 1e-12

plt.rcParams.update({"font.family":"DejaVu Sans","font.size":8.7, "pdf.fonttype":42,
                     "axes.spines.top":False, "axes.spines.right":False,
                     "axes.linewidth":.65,"xtick.major.size":2.5,"ytick.major.size":2.5})
fig, (ax, bx) = plt.subplots(2,1,figsize=(5.6,3.27),sharex=True)
fig.subplots_adjust(left=.117,right=.982,top=.905,bottom=.135,hspace=.55)
colors = ["#193d60","#177e81","#b45328","#585399"]
for idx,c in zip([8,23,39,55],colors):
    ax.plot(k[:idx+1],a[:idx+1,idx],color=c,lw=1.5)
    ax.plot(idx,a[idx,idx],"o",color=c,ms=3.8)
    ax.plot([idx,idx+1],[a[idx,idx],0],":",lw=1,color=c)
    ax.annotate(f"{idx}",(idx,a[idx,idx]),xytext=(4,-2),textcoords="offset points",color=c,va="center")
ax.set(xlim=(-.25,64.25),ylim=(0,17.8),yticks=[0,8,16],ylabel=r"$a_{tk}$")
ax.set_title("A   Upper endpoints for four column groups",loc="left",weight="bold",fontsize=9,pad=5)
mass = a*w
bins=[(0,15),(16,31),(32,47),(48,63),(64,64)]
palette=["#193d60","#177e81","#b45328","#585399","#e2b440"]
vals=[mass[:,i:j+1].sum(axis=1) for i,j in bins]
bx.stackplot(k,*vals,colors=palette,lw=0)
for x,y,z in [(4,.48,"0–15"),(20,.48,"16–31"),(36,.48,"32–47"),(51,.48,"48–63")]:
    bx.text(x,y,z,color="white",ha="center",va="center",fontsize=8)
bx.text(62.55,.62,"64",ha="center",fontsize=8,color="#352c0e")
bx.set(ylim=(0,1.03),xticks=np.arange(0,L+1,8),yticks=[0,.5,1],yticklabels=["0","0.5","1"],
       xlabel="Slot $t$",ylabel=r"$\sum_k w_k a_{tk}$")
bx.set_title("B   Contributions by group index, with the same weights at every slot",loc="left",weight="bold",fontsize=8.8,pad=6)
fig.savefig(Path(__file__).with_name("profiles.pdf"),metadata={"Author":"Shuming Chang","CreationDate":None})
