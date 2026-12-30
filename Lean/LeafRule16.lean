import LeafCover16

/-! Recover a concrete valid rule for each accepted secondary record.
Only the spatial comparison between fullCost and the reported ratio
is retained as an arithmetic obligation. -/
namespace OddCoverSecondary
open OddCoverShape OddCoverMixed OddCoverGroups OddCoverReserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

abbrev F16 := frame16 2

def Record.stage (r : Record) : ℕ :=
  if r.h = 17 then 0 else if r.l = 17 then 1 else 2

lemma match_of_choice {D : Site F16} (hd : (D.row,D.col,D.bl) = decodeV16 47)
    {j i w : ℕ} {r : Record} {e : Entry}
    (H : Chosen j (F16.idx D.cutX) (F16.idx D.cutY) i r e w) :
    D.Matches r.stage e := by
  obtain ⟨hs,_,hf,hh,hl,_⟩ := H.same
  refine ⟨hs,?_,?_,?_⟩
  · rw [hd,vcode16 47 (by decide)]
    exact hf
  · rw [hh,Record.stage]
    have := H.hor
    split_ifs <;> omega
  · rw [hl,Record.stage]
    have := H.ver
    have hp := H.stage
    split_ifs <;> omega

def observed16 (q : Quad) (z : Grid) : Fin 5 :=
  ⟨q.score F16 z,Nat.lt_succ_of_le (Quad.score_le q F16 z)⟩

def selector16 {D : Site F16} {e : Entry} {w : ℕ} (r : Record)
    (hm : D.Matches r.stage e) (hv : Valid e w) (q p : Quad) : Rule :=
  tableRule hm hv (observed16 q) (if r.i = 280 then (fun _ => 0) else observed16 p)

lemma selector_obs {D : Site F16} {e : Entry} {w : ℕ} (r : Record)
    (hm : D.Matches r.stage e) (hv : Valid e w) (q p : Quad) :
    Observes F16 (selector16 r hm hv q p) q p := by
  intro z _
  unfold selector16
  split
  · exact ⟨le_rfl,Nat.zero_le _⟩
  · exact ⟨le_rfl,le_rfl⟩

/-- No numerical estimate for fullCost is assumed by the scans. This is
the upper comparison that would still have to be proved for the records. -/
def LeafUpper16 : Prop :=
  ∀ (D : Site F16) (hd : (D.row,D.col,D.bl) = decodeV16 47)
    (j : ℕ) (_ : j = 11 ∨ j = 151 ∨ j = 207) (p : Quad)
    (r : Record) (e : Entry) (w : ℕ)
    (H : Chosen j (F16.idx D.cutX) (F16.idx D.cutY) (quadCode p).val r e w)
    (k : Fin 140),
    1000000000 * fullCost D r.stage 12 9
      (selector16 r (match_of_choice hd H) H.valid (decodeQ16 j) p) (decodeQ16 j) p k ≤
      (r.ratio (quadCode p).val : ℝ) * supportMass w k

theorem secondary_paid (h : LeafUpper16) (D : Site F16)
    (hd : (D.row,D.col,D.bl) = decodeV16 47)
    (j : ℕ) (hj : j = 11 ∨ j = 151 ∨ j = 207) (p : Quad) :
    Paid15 D (decodeQ16 j) p := by
  let x : Fin 16 := ⟨F16.idx D.cutX,(F16.idx_spec _ D.inX).1⟩
  let y : Fin 16 := ⟨F16.idx D.cutY,(F16.idx_spec _ D.inY).1⟩
  obtain ⟨r,e,w,H⟩ := picked j hj x y (quadCode p)
  have hm := match_of_choice hd H
  let q := decodeQ16 j
  let W := selector16 r hm H.valid q p
  refine ⟨r.stage,12,9,W,by decide,by decide,selector_obs r hm H.valid q p,?_⟩
  intro a c t
  let k := vertexCode (a,c,t)
  have he : D.funds r.stage W a (c,t) = supportMass w k :=
    Site.funds_match hm H.valid _ _ _ _
  have hg := (OddCoverGap.uniform H.member k).2.1
  rw [he]
  refine ⟨(by norm_num : (20:ℝ)/3 ≤ 25/3).trans hg,?_⟩
  have ho := of_decide_eq_true H.checked
  have hx : (r.ratio (quadCode p).val : ℝ) ≤ 999999980 :=
    by exact_mod_cast ho.2.2.trans (limit_le r.j)
  have hs : 0 ≤ supportMass w k := (by norm_num : (0:ℝ) ≤ 25/3).trans hg
  have hb : 1000000000 * fullCost D r.stage 12 9 W q p k ≤
      999999980 * supportMass w k :=
    (h D hd j hj p r e w H k).trans (mul_le_mul_of_nonneg_right hx hs)
  change fullCost D r.stage 12 9 W q p k ≤ _ * supportMass w k
  linarith only [hb]

theorem special_of_leaf_upper (h : LeafUpper16) : Regime16 special16 := by
  have one (j : ℕ) (hj : j = 11 ∨ j = 151 ∨ j = 207) : KeyBudget16 (2,j,47) :=
    Or.inr (fun D hd p => secondary_paid h D hd j hj p)
  intro k hk
  simp only [special16,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl
  · exact one 11 (by decide)
  · exact one 151 (by decide)
  · exact one 207 (by decide)

end
end OddCoverSecondary
#print axioms OddCoverSecondary.match_of_choice
#print axioms OddCoverSecondary.secondary_paid
#print axioms OddCoverSecondary.special_of_leaf_upper
#check OddCoverSecondary.special_of_leaf_upper
