"""Render the PR figures from the four completed microbenchmark TSVs."""
import csv
import io
from math import ceil
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image

rows = [("rgb-water-fog", "RGB · water and fog"), ("rgb-gel", "RGB · color gel"), ("scalar-fog", "Scalar · fog"), ("scalar-sine", "Scalar · sine"), ("scalar-partial-max", "Scalar · partial max")]
runs = ["base-1", "head-1", "head-2", "base-2"]
raw = Path(sys.argv[1])
out = Path(sys.argv[2])
out.mkdir(exist_ok=True)
def read(run):
    with (raw / (run + ".tsv")).open() as src:
        output = {}
        for row in csv.DictReader(src, delimiter="\t"):
            output.setdefault(row["workload"], []).append(int(row["allocated_bytes"]) / int(row["calls"]))
        return output

data = {run:read(run) for run in runs}
def median(runs, case):
    values = sorted(x for r in runs for x in data[r][case])
    return values[ceil(len(values)/2)-1]/1000

def render(groups, title):
    plt.rcParams.update({"font.family":"DejaVu Sans", "font.size":10, "axes.spines.top":False, "axes.spines.right":False, "axes.spines.left":False, "axes.spines.bottom":False})
    fig, ax = plt.subplots(figsize=(8.2,3.9),dpi=125,facecolor="#ffffff")
    fig.subplots_adjust(left=.24, right=.92, top=.81, bottom=.22)
    fig.text(.045,.93,title,fontsize=15,weight="bold",color="#17232b")
    for i,(keys,label,color) in enumerate(groups):
        delta=(i-(len(groups)-1)/2)*.36
        vals=[median(keys,k) for k,_ in rows]
        bars=ax.barh([j+delta for j in range(len(rows))],vals,height=.31 if len(groups)>1 else .44,label=label,color=color,zorder=2)
        ax.bar_label(bars,labels=[f"{v:.2f}" for v in vals],fontsize=9,padding=3,color="#273541")
    ax.set(yticks=range(len(rows)),yticklabels=[name for _,name in rows],xlim=(0,48),ylim=(4.55,-.55))
    ax.tick_params(length=0,labelcolor="#334350")
    ax.grid(axis="x",color="#e2e8eb",zorder=0)
    ax.set_xlabel("Median allocated kB per evaluation (1 kB = 1,000 bytes)")
    fig.legend(loc="upper right",bbox_to_anchor=(.965,.922),frameon=False,ncol=len(groups),fontsize=9)
    fig.text(.045,.032,"OpenJDK 21 · shared Linux host · compiled expressions · thread allocation counters",fontsize=9,color="#495862")
    buf=io.BytesIO()
    fig.savefig(buf,format="png")
    plt.close(fig)
    return Image.open(buf).convert("RGB")

colors=["#566e85","#008276"]
base=["base-1","base-2"]
head=["head-1","head-2"]
render([(base,"Before",colors[0]),(head,"Candidate",colors[1])],"Temporary allocation per expression").save(out / "operand-allocations.png")
frames=[]
for i,r in enumerate(runs):
    label="Candidate" if r.startswith("head") else "Before"
    frames.append(render([([r],label,colors[int(label=="Candidate")])],f"Allocation across four JVM runs · {i+1}/4"))
frames[0].save(out/"operand-runs.gif",save_all=True,append_images=frames[1:],duration=1300,loop=0,optimize=True)
