import HingeCache17

/-! A sharper upper bound. Keep the branch of the horizontal mark instead
of dropping every coordinate. A row on a different branch can contribute
to the intercept only in the chosen column or the chosen block. A block
away from both the chosen branch and column can contribute only in one row. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

section
variable (F : Frame) (w : Weight) (b : Fin 2) (r : Row) (c : Col) (k : Block)

def coordR (z : Grid) :=
  if r = z.1 ∧ (b = branch z.1 ∨ c = z.2) then w z else 0

def coordC (z : Grid) :=
  if b = branch z.1 ∧ c = z.2 then w z else 0

def coordK (z : Grid) :=
  if k = F.block z ∧ (b = branch z.1 ∨ c = z.2 ∨ r = z.1) then w z else 0

theorem score_parts (z : Grid) :
    w z * (Quad.score (b,r,c,k) F z - 1) =
      coordR w b r c z + coordC w b c z + coordK F w b r c k z := by
  by_cases h : b = branch z.1 <;> by_cases i : r = z.1 <;>
    by_cases j : c = z.2 <;> by_cases l : k = F.block z <;>
    simp [Quad.score,coordR,coordC,coordK,h,i,j,l] <;> ring

def maxRow (d : Fin 2) :=
  line fun s : Row => if branch s = d then (hingeTable F w).row s else 0

def opposite :=
  F.active.sup (fun z => if b ≠ branch z.1 ∧ c = z.2 then w z else 0)

def aligned : Prop :=
  ∃ z ∈ F.active, k = F.block z ∧ (b = branch z.1 ∨ c = z.2)

def cappedBlock :=
  if aligned F b c k then (hingeTable F w).block k else (hingeTable F w).largest

lemma row_upper : (hingeTable F w).row r ≤ maxRow F w (branch r) := by
  have h := line_le.mp (le_refl (maxRow F w (branch r))) r
  simpa only [if_true] using h

lemma sum_one {s : Finset Grid} {f : Weight} {B : ℕ}
    (h : ∀ z ∈ s, 0 < f z → f z ≤ B)
    (hu : ∀ x ∈ s, 0 < f x → ∀ y ∈ s, 0 < f y → x = y) :
    ∑ z ∈ s, f z ≤ B := by
  by_cases he : ∃ z ∈ s, 0 < f z
  · obtain ⟨z,hz,hp⟩ := he
    rw [sum_eq_single_of_mem z hz]
    · exact h _ hz hp
    · exact fun y hy hne => Nat.eq_zero_of_not_pos (fun ht => hne (hu _ hy ht _ hz hp))
  · rw [sum_eq_zero fun z hz => Nat.eq_zero_of_not_pos (fun ht => he ⟨z,hz,ht⟩)]
    exact Nat.zero_le _

lemma coordR_bound :
    (∑ z ∈ F.active, coordR w b r c z) ≤
      if b = branch r then maxRow F w (branch r) else opposite F w b c := by
  split_ifs with hb
  · refine le_trans (sum_le_sum (g:=onRow r w) (fun z _ => ?_)) (row_upper F w r)
    unfold coordR onRow
    split_ifs <;> first | omega | tauto
  · have hit (z : Grid) (h : 0 < coordR w b r c z) :
        r = z.1 ∧ c = z.2 ∧ b ≠ branch z.1 := by
      unfold coordR at h
      split_ifs at h with hh
      · have hn := hb
        rw [hh.1] at hn
        exact ⟨hh.1,hh.2.resolve_left hn,hn⟩
      · omega
    apply sum_one
    · intro z hz hp
      obtain ⟨hr,hc,hd⟩ := hit z hp
      refine le_trans ?_ (le_sup (f:=fun y => if b ≠ branch y.1 ∧ c = y.2 then w y else 0) hz)
      simp [coordR,hr,hc,hd]
    · intro x _ hx y _ hy
      exact Prod.ext ((hit x hx).1.symm.trans (hit y hy).1)
        ((hit x hx).2.1.symm.trans (hit y hy).2.1)

lemma coordK_bound :
    (∑ z ∈ F.active, coordK F w b r c k z) ≤ cappedBlock F w b c k := by
  unfold cappedBlock
  split_ifs with ha
  · refine sum_le_sum (g:=onBlock F k w) fun z _ => ?_
    unfold coordK onBlock
    split_ifs <;> first | omega | tauto
  · have hit (z : Grid) (hz : z ∈ F.active) (h : 0 < coordK F w b r c k z) :
        r = z.1 ∧ k = F.block z := by
      unfold coordK at h
      split_ifs at h with hh
      · refine ⟨?_,hh.1⟩
        rcases hh.2 with hb|hc|hr
        · exact False.elim (ha ⟨z,hz,hh.1,Or.inl hb⟩)
        · exact False.elim (ha ⟨z,hz,hh.1,Or.inr hc⟩)
        · exact hr
      · omega
    apply sum_one
    · intro z hz _
      refine le_trans ?_ (le_sup (f:=w) hz)
      unfold coordK
      split <;> omega
    · intro x hx hxp y hy hyp
      obtain ⟨hrx,hkx⟩ := hit x hx hxp
      obtain ⟨hry,hky⟩ := hit y hy hyp
      have hxy := blockNumber_inj F.b (branch x.1,x.2) (branch y.1,y.2)
        (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1 (hkx.symm.trans hky)
      exact Prod.ext (hrx.symm.trans hry) (congrArg (fun p : Fin 2 × Col => p.2) hxy)
end

abbrev Position := Fin 2 × Col × Block
def collapse (p : Cube) : Position := (branch p.1,p.2)

def branchPeak (F : Frame) (w : Weight) (b : Fin 2) (u v : ℕ) (p : Position) :=
  let H := hingeTable F w
  let d := p.1
  let c := p.2.1
  let k := p.2.2
  let x := maxRow F w d
  ((if b = d then x else opposite F w b c) +
    (∑ z ∈ F.active, coordC w b c z) + cappedBlock F w b c k) +
    u*x + v*H.col c + v*H.block k + H.largest*((u+1)*(v+1))

theorem branchPeak_bound (F : Frame) (w : Weight) (b : Fin 2) (u v : ℕ) (p : Cube) :
    candidate F (hingeTwo w) b u v p ≤ branchPeak F w b u v (collapse p) := by
  obtain ⟨r,c,k⟩ := p
  rw [candidate_exact]
  have hx : (hingeTable F w).intercept (b,r,c,k) ≤
      (if b = branch r then maxRow F w (branch r) else opposite F w b c) +
      (∑ z ∈ F.active, coordC w b c z) + cappedBlock F w b c k := by
    simp only [hingeTable,score_parts,sum_add_distrib]
    exact Nat.add_le_add (Nat.add_le_add_right (coordR_bound F w b r c) _)
      (coordK_bound F w b r c k)
  have ht : (hingeTable F w).touched (b,r,c,k) ≤ (hingeTable F w).largest := by
    simp only [hingeTable]
    refine Finset.sup_le fun z hz => le_trans ?_ (le_sup (f:=w) hz)
    unfold touch
    split <;> omega
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add hx (Nat.mul_le_mul_left _ (row_upper F w r))) _) _)
    (max_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ ht))

end
end OddCoverAxes
#print axioms OddCoverAxes.branchPeak_bound
