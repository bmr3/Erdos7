from pathlib import Path
from ast import literal_eval
import sys
out=Path(sys.argv[1])
reps=literal_eval((out/'Gather26.lean').read_text().split('def reps : List Nat := ')[1].splitlines()[0])
def write(f,s):
    (out/(f+'.lean')).write_text(s+'end Gather26\n')
def start(fs):
    return ''.join('import '+f+'\n' for f in ['Components26']+fs)+'''namespace Gather26
open OddCoverShape
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
set_option Elab.async false
'''
def cases(x,vs):
    return '  rcases (show '+' ∨ '.join(f'{x} = {i}' for i in vs)+' by omega) with '+'|'.join(['rfl']*len(vs))+'\n'
s=start([])+'''open Panel26 OddCoverAxes
theorem panel_pos {u : Nat} (hu : 0 < u) (x : Row) (b : Fin 2) (T : Panel26.Book) (d : Nat) :
    Panel26.panel x b u T d = Panel26.panel 0 b u T d := by
  have hi : item x b u T = item 0 b u T := by
    funext s z
    rcases u with _|_|u
    · contradiction
    · rfl
    · rfl
  unfold panel
  rw [hi]
'''
write('PanelAny26',s)
for b in range(2):
    fs=['PanelAny26']+[f'Test26X{x}B{b}U{u}' for u in range(12) for x in range(5 if u==0 else 1)]
    s=start(fs)+f'''open Panel26
theorem vert{b} (x : Row) (u : Nat) (hu : u < 12) :
    ∃ T, tableCheck u T = true ∧ panel x {b} u T (vertical x.val {b} u) = true := by
'''
    s+=cases('u',list(range(12)))
    s+='  · '+cases('x',range(5)).lstrip().replace("by omega","by exact (show ∀ a : Row, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 by decide +kernel) x")
    for x in range(5):
        s+=f'    · exact ⟨T0,table0,chkX{x}B{b}U0⟩\n'
    for u in range(1,12):
        s+=f'  · refine ⟨T{u},table{u},?_⟩\n    rw [panel_pos (by decide : 0 < {u})]\n    exact chkX0B{b}U{u}\n'
    write(f'Vertical26x{b}',s)
for j in range(4):
    sub=reps[j*6:j*6+6]
    s=start([f'Edge26x{k:02}' for k in sub])+f'''open Border26
theorem hor{j} (n : Nat) (hn : n ∈ ({sub} : List Nat)) (b : Fin 2) :
    ∃ F, (∀ x : Bool, (List.range 12).all (tab F x) = true) ∧
    verify (decodeV16 n) b F (horizontal n b.val) = true := by
  refine ⟨T,tableOK,?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
'''
    for k in sub:
        for b in range(2):
            s+=f'  · exact paidJ{k}B{b}\n'
    write(f'Horizontal26x{j}',s)
s=start([f'{kind}Check26x{b}' for b in (0,1) for kind in ['Rows','Edge','Move']])+'''
theorem readings : Readings := by
  constructor
  · intro x b i
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact List.all_eq_true.mp (List.all_eq_true.mp rowsPaid0 x.val (List.mem_range.mpr x.isLt)) _ (List.mem_range.mpr i.isLt)
    · exact List.all_eq_true.mp (List.all_eq_true.mp rowsPaid1 x.val (List.mem_range.mpr x.isLt)) _ (List.mem_range.mpr i.isLt)
  · intro j hj b i
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact List.all_eq_true.mp (List.all_eq_true.mp borderPaid0 j hj) _ (List.mem_range.mpr i.isLt)
    · exact List.all_eq_true.mp (List.all_eq_true.mp borderPaid1 j hj) _ (List.mem_range.mpr i.isLt)
  · intro b i
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact List.all_eq_true.mp carried0 _ (List.mem_range.mpr i.isLt)
    · exact List.all_eq_true.mp carried1 _ (List.mem_range.mpr i.isLt)
'''
write('Readings26',s)
s=start(['Vertical26x0','Vertical26x1']+[f'Horizontal26x{k}' for k in range(4)]+['Readings26'])
s+='''theorem all_vertical : Vertical := by
  intro x b u hu
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · exact vert0 x u hu
  · exact vert1 x u hu

theorem all_horizontal : Horizontal := by
  intro n hn b
'''
s+='  have he : reps = '+ ' ++ ('.join(str(reps[j*6:j*6+6]) for j in range(4))+'))) := by rfl\n'
s+='''  rw [he] at hn
  simp only [List.mem_append] at hn
  rcases hn with h|h|h|h
  · exact hor0 n h b
  · exact hor1 n h b
  · exact hor2 n h b
  · exact hor3 n h b

theorem zero_paid : Closed := closed all_vertical all_horizontal readings
#print axioms zero_paid
'''
write('AllZero26',s)
