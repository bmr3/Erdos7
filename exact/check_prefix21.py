"""Exact integer control of positive-positive layers, central first tariffs."""
import numpy as np
import itertools
import json
from pathlib import Path
import sys

SHAPES = [(0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1)]
MARKS = np.array(list(itertools.product(range(2),range(5),range(4),range(7))))
RATES = [216196296, 36032716]

def coefficients(s):
    b,r,c=SHAPES[s]
    cells=[(int(i>=2),i,j) for i in range(5) for j in range(4)
           if (int(i>=2),j)!=(b,0) and (i,j)!=(r,c)]
    table=np.array([(a,i,j,4*a+j-int(4*a+j>4*b)) for a,i,j in cells])
    hits=MARKS[:,:,None]==table.T[None,:,:]
    assert (hits.sum(1).max(1)>=1).all()
    return (np.maximum(0,hits.sum(1)-1).sum(1),hits[:,1,:].sum(1),hits[:,2:,:].sum((1,2)))

def project(values):
    a=values.reshape(2,5,4,7)
    return np.stack([np.broadcast_to(a.max(axis=axes,keepdims=True),a.shape).ravel()
                     for axes in ((),(1,),(2,),(1,2),(3,),(1,3),(2,3),(1,2,3))])

def interior(s):
    offset,row,col=coefficients(s)
    result=np.zeros((280,2),dtype=np.int64)
    base={(i,j):project(offset+i*row+j*col) for i in (1,2) for j in (1,2)}
    for u in range(1,12):
        for v in range(1,9):
            t=(u+1)*(v+1)
            grid=base[min(2,u),min(2,v)]+max(0,u-2)*project(row)+max(0,v-2)*project(col)
            assert np.array_equal(grid,project(offset+u*row+v*col))
            proj=np.array([1,u,v,u*v,v,u*v,v*v,u*v*v])@(grid+t)
            d=(u+1)*(v+1)**2*3**(u+1)*5**(v+1)
            result+=(8*proj[:,None]*np.array(RATES)+d-1)//d
    return result

if __name__=='__main__':
    for s in range(6):
        vals=interior(s)
        print(s,vals[0],vals[-1],vals.min(0),vals.max(0))
