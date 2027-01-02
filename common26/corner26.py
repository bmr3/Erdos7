from pathlib import Path
import sys
root=Path(sys.argv[1])
def table(h):
 b,j=divmod(h,20)
 i,c=divmod(j,4)
 r=int(i>=2)
 t=4*r+c
 t=t if t<4*b else max(0,t-1)
 masks=[0]*5
 for k in range(280):
  n=(k//140==r)+(k//28%5==i)+(k//7%4==c)+(k%7==t)
  masks[n]+=1<<(64*k)
 return '⟨'+','.join(map(hex,masks))+'⟩'
def tree(a,b):
 if a+1==b:return table(a)
 m=(a+b)//2
 return f'(if j < {m} then\n{tree(a,m)}\nelse\n{tree(m,b)})'
s='''import Init
namespace CommonCorner26
set_option maxRecDepth 16000
set_option Elab.async false
structure Five where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
def patterns (j : Nat) : Five :=
'''+tree(0,40)+'\nend CommonCorner26\n'
(root/'Patterns26.lean').write_text(s)
for batch in range(6):
 ids=range(4*batch,4*(batch+1))
 result=''.join('import Joint24x%03i\n'%i for i in ids)+'import Corner26\nnamespace CommonCorner26\nopen OddCoverReplay24\nset_option maxRecDepth 50000\nset_option maxHeartbeats 120000000\nset_option Elab.async false\n'
 for i in ids:
  result+=f'theorem verified{i:03} : entriesJoint24x{i:03}.all check = true := by decide +kernel\n'
 result+='end CommonCorner26\n'
 (root/f'CCBatch26x{batch}.lean').write_text(result)
