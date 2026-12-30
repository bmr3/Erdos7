import Low14

/-! Reduced numerical target. The same rule and stage must pay for all
140 vertices. The high digits of the anchor positions and both original
spatial sums have disappeared from the target. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverReserve OddCoverMargin
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {n a b : ℕ} {F : Frame} {d t : Table n}

def middle (X Y : Grid → Fin 5) : Rule where
  w _ i := if i = 1 then 1 else 0
  nn _ _ := by split <;> norm_num
  le _ := by simp
  x := X
  y := Y

lemma middle_mass (X Y : Grid → Fin 5) (z : Grid) : (middle X Y).mass z = 1 := by
  simp [middle, Rule.mass]

def Site.shareAt (S : Site F) (W : Rule) (k : Fin 140) :=
  S.funds 0 W (vertexCode.symm k).1 (vertexCode.symm k).2

def Site.smallCase (S : Site F) (a b : ℕ) (d : Table n) (P : LowPositions n) :=
  ∃ (mode : Bool) (X Y : Grid → Fin 5), ∀ k,
    S.vertex a b d P 0 (middle X Y) k * supportMass (F.early mode) k ≤
      S.shareAt (middle X Y) k * amount (F.early mode) k

def Site.rowCase (S : Site F) (a b : ℕ) (d : Table n) (P : LowPositions n) :=
  ∃ (s : ℕ) (e : Entry) (row : ℕ) (hm : S.Matches s e) (hv : Valid e row),
    s ≤ 2 ∧ row ∈ OddCoverAudit.rows ∧ ∃ X Y, ∀ k,
      S.vertex a b d P s (tableRule hm hv X Y) k ≤ amount row k

theorem Region.small_upper (R : Region F d t a b) (ha : 1 ≤ a)
    (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2)
    (h : R.toSite.smallCase a b d (low t)) : R.firstPaid := by
  obtain ⟨mode,X,Y,H⟩ := h
  let W := middle X Y
  refine ⟨mode,W,fun z _ => middle_mass X Y z, (R.bill_le_vertices ha hd he 0 W).trans ?_⟩
  refine sum_le_sum fun k _ => ?_
  have hs := (OddCoverGap.uniform (F.early_mem mode) k).2.1
  have hi : 0 < supportMass (F.early mode) k := lt_of_lt_of_le (by norm_num) hs
  rw [R.vertex_eq,Region.earlyScale,div_mul_eq_mul_div,le_div_iff₀ hi,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (H k) (R.coeff_nn k)

theorem Region.row_upper (R : Region F d t a b) (ha : 1 ≤ a)
    (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2)
    (h : R.toSite.rowCase a b d (low t)) : R.upper := by
  obtain ⟨s,e,row,hm,hv,_,hr,X,Y,H⟩ := h
  refine .inr ⟨s,e,row,hm,hv,hr,X,Y,(R.bill_le_vertices ha hd he s _).trans ?_⟩
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (R.coeff_nn k)
  rw [R.vertex_eq]
  exact H k

def Vertices14 : Prop :=
  ∀ (F : Frame) (S : Site F) (P : LowPositions (OddCoverMargin.count compact14)),
    S.smallCase 18 12 (depths compact14) P ∨ S.rowCase 18 12 (depths compact14) P

theorem upper_of_vertices (h : Vertices14) : Upper14 := by
  intro P
  have ha : ∀ i, depths compact14 i 0 ≤ 18+3 := fun i => bounded compact14 i 0
  have hb : ∀ i, depths compact14 i 1 ≤ 12+2 := fun i => bounded compact14 i 1
  obtain ⟨F,hc,⟨R⟩,_⟩ := region_geometry _ (anchors compact14 P) 18 12
    (inj_depths compact14) (nonzero compact14) ha hb
  refine ⟨F,hc,R,?_⟩
  rcases h F R.toSite (low (anchors compact14 P)) with he | hr
  · exact .inl (R.small_upper (by decide) ha hb he)
  · exact R.row_upper (by decide) ha hb hr

theorem goal_of_vertices (h : Vertices14) : Goal13 := goal_of_upper (upper_of_vertices h)

theorem layouts_of_vertices (h : Vertices14) : CoversLayouts OddCoverAudit.rows :=
  layouts_of_full (goal_of_vertices h)

theorem rank_ten_of_vertices (h : Vertices14)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : OddCoverBridge.Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_full (goal_of_vertices h) c

end
end OddCoverShape
#print axioms OddCoverShape.upper_of_vertices
#print axioms OddCoverShape.goal_of_vertices
#print axioms OddCoverShape.layouts_of_vertices
#print axioms OddCoverShape.rank_ten_of_vertices
#check OddCoverShape.rank_ten_of_vertices
