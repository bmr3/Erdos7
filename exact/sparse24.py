"""Measure and verify the minimum number of common layers per marked job.

Run python3 sparse24.py path/to/Lean [--csv witness.csv]. No NumPy required.
The optional CSV records the bit mask with bit 9*u+v indicating a common
layer. All other layers use the independently maximized score of the
same branch. See the companion note for the precise comparison model.
"""
from collections import Counter
from common24 import prices,selected
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import csv
import os
import subprocess

def run(folder,dest):
    def read(name):return (folder/(name+'.lean')).read_text()
    jobs=selected(read)
    inputs=[' '.join(map(str,prices(read('PriceData21'))))]
    for (g,lane,p),(budget,marks,_) in jobs.items():
        sub=sorted(j for j in marks if j<140)
        assert marks==set(sub).union(j+140 for j in sub)
        inputs.append(' '.join(map(str,[g,lane,p,budget,len(sub),*sub])))
    with TemporaryDirectory() as d:
        exe=Path(d)/'sparse24'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17','-Wall','-Wextra',
                        str(Path(__file__).with_suffix('.cpp')),'-o',str(exe)],check=True)
        res=subprocess.run([str(exe)],input='\n'.join(inputs)+'\n',text=True,
                           stdout=subprocess.PIPE,check=True)
    rows=[]
    counts=Counter()
    kinds=Counter()
    seen=set()
    for line in res.stdout.splitlines():
        g,r,p,j,limit,free,total,k,lo,hi,t,e=map(int,line.split())
        mask=lo+(hi<<64)
        assert 0<=mask<1<<108 and mask.bit_count()==k
        assert 0<=total<=limit==jobs[g,r,p][0] and total<=free
        assert j in jobs[g,r,p][1] and (g,r,p,j) not in seen
        assert (free<=limit)==(k==0)
        if k:
            assert 0<t and 0<=e and (k-1)*t+e < free-limit
        else:
            assert t==e==0
        seen.add((g,r,p,j))
        counts[k]+=1
        val=mask
        while val:
            i=(val&-val).bit_length()-1
            kinds[2*(i//9>0)+(i%9>0)]+=1
            val-=1<<i
        rows.append([g,r,p,j,limit,free,total,k,hex(mask),t,e])
    assert len(seen)==len(rows)==200262
    print('PASS all 200262 marked comparisons with sparse common layers and threshold lower bounds')
    print('checked pairs (mark,layer)',sum(k*v for k,v in counts.items()),'of',108*len(seen))
    print('separately corner, rows, columns, interior',*[kinds[i] for i in range(4)])
    print('histogram (minimum number of coupled layers, number of jobs)',sorted(counts.items()))
    if dest:
        with dest.open('w',newline='') as f:
            out=csv.writer(f)
            out.writerow('group lane vertex mark budget independent sparse count mask threshold excess'.split())
            out.writerows(rows)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean',type=Path)
    parser.add_argument('--csv',type=Path)
    a=parser.parse_args()
    run(a.lean,a.csv)
