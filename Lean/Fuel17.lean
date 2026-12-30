import BaseData17

/-! A small checker for the six unconditioned reserve tables. -/
namespace OddCoverPacked
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

abbrev Point17 := Fin 5 × Fin 4 × Fin 7
abbrev Form17 := Fin 2 × Fin 5 × Fin 4

def shape (s : Nat) : Form17 :=
  if s = 0 then (0,2,0) else if s = 1 then (0,2,1) else if s = 2 then (1,0,0)
  else if s = 3 then (1,0,1) else if s = 4 then (1,2,1) else (0,0,1)

def cellValue (q : Form17) (p : Point17) (i : Fin 5) (j : Fin 4) :=
  let a : Fin 2 := if i.val < 2 then 0 else 1
  let z := 4*a.val + j.val
  let b : Fin 7 := ⟨if z < 4*q.1.val then z else z-1,by dsimp [z];split <;> omega⟩
  if (a,j) ≠ (q.1,0) ∧ (i,j) ≠ (q.2.1,q.2.2) then
    (6 - (if p.1 = i then 3 else 0)) *
      (20 - ((if p.2.1 = j then 5 else 0) + (if p.2.2 = b then 5 else 0)))
  else 0

def fuel (s : Nat) (p : Point17) :=
  1000 * ((List.finRange 5).map fun i =>
    ((List.finRange 4).map (cellValue (shape s) p i)).sum).sum - 105000

def index (p : Point17) := 28*p.1.val+7*p.2.1.val+p.2.2.val
def fuelTest (s : Nat) :=
  (List.finRange 5).all fun r => (List.finRange 4).all fun c => (List.finRange 7).all fun b =>
    slot (fuelWord s) (index (r,c,b)) == fuel s (r,c,b)

theorem sixFuel : fuelTest 0 && fuelTest 1 && fuelTest 2 &&
    fuelTest 3 && fuelTest 4 && fuelTest 5 := by decide +kernel

theorem fuelTest_all (s : Nat) : fuelTest s = true := by
  have h := sixFuel
  simp only [Bool.and_eq_true] at h
  by_cases h0 : s = 0
  · exact h0.symm ▸ h.1.1.1.1.1
  by_cases h1 : s = 1
  · exact h1.symm ▸ h.1.1.1.1.2
  by_cases h2 : s = 2
  · exact h2.symm ▸ h.1.1.1.2
  by_cases h3 : s = 3
  · exact h3.symm ▸ h.1.1.2
  by_cases h4 : s = 4
  · exact h4.symm ▸ h.1.2
  have hs : shape s = shape 5 := by
    simp only [shape,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4]
    rfl
  have hw : fuelWord s = fuelWord 5 := by
    rw [fuelWord,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rfl
  have he : fuel s = fuel 5 := by
    funext p
    rw [fuel,fuel,hs]
  rw [fuelTest,hw,he]
  exact h.2

theorem fuel_eq (s : Nat) (p : Point17) : slot (fuelWord s) (index p) = fuel s p := by
  obtain ⟨i,j,k⟩ := p
  have h := List.all_eq_true.mp (fuelTest_all s) i (List.mem_finRange i)
  have t := List.all_eq_true.mp h j (List.mem_finRange j)
  exact eq_of_beq (List.all_eq_true.mp t k (List.mem_finRange k))

end OddCoverPacked
#print axioms OddCoverPacked.fuel_eq
