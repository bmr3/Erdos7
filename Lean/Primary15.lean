import Join15

/-! A stage-zero witness can pay for every secondary mark and both
cuts at once. The remaining search can therefore start from the 6 × 140 × 280
primary keys and refine only those that need more information. -/
namespace OddCoverGroups
open Finset OddCoverLive OddCoverAnalytic OddCoverShape OddCoverMixed OddCoverMargin OddCoverSlots
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
variable {F : Frame}

def priorCost (D : Site F) (s U V : ℕ) (W : Rule) (j : Quad) (k : Fin 140) :=
  let T := firstTariff W
  6/7 * short D s U V k T j + 1/7 * shortPeak D s U V k T +
    slope F T * edgeTail F.active.card U V +
      ∑ r : Profile15, (shortPeak D s U V k (fullPrice W r) +
        slope F (fullPrice W r) * edgeTail F.active.card U V)

theorem full_le_prior (D : Site F) (s U V : ℕ) (W : Rule) (j l : Quad) (k : Fin 140) :
    fullCost D s U V W j l k ≤ priorCost D s U V W j k := by
  have hl : short D s U V k (firstTariff W) l ≤ shortPeak D s U V k (firstTariff W) :=
    le_sup' _ (mem_univ _)
  simp only [fullCost,firstPeaks,priorCost]
  exact add_le_add (add_le_add (by linarith only [hl]) le_rfl) le_rfl

def leadingSite (F : Frame) (v : Row × VertY) : Site F :=
  ⟨v.1,v.2.1,v.2.2,F.inhabited_active.choose,F.inhabited_active.choose,
    F.inhabited_active.choose_spec,F.inhabited_active.choose_spec⟩

def Prior15 (F : Frame) (v : Row × VertY) (j : Quad) : Prop :=
  ∃ W : Rule, (∀ z ∈ F.active, (W.x z).val ≤ j.score F z ∧ (W.y z).val = 0) ∧
    ∀ i c t, 20/3 ≤ (leadingSite F v).funds 0 W i (c,t) ∧
      priorCost (leadingSite F v) 0 12 9 W j (vertexCode (i,c,t)) ≤
        (49999999/50000000)*(leadingSite F v).funds 0 W i (c,t)

theorem paid_prior (D : Site F) (j l : Quad) (hp : Prior15 F (D.row,D.col,D.bl) j) :
    Paid15 D j l := by
  obtain ⟨W,hw,h⟩ := hp
  let E := leadingSite F (D.row,D.col,D.bl)
  have hs : SameSite 0 D E := ⟨rfl,rfl,rfl,by omega,by omega⟩
  refine ⟨0,12,9,W,by decide,by decide,fun z hz =>
    ⟨(hw z hz).1,(hw z hz).2.le.trans (Nat.zero_le _)⟩,fun i c t => ?_⟩
  have he : D.funds 0 W i (c,t) = E.funds 0 W i (c,t) := by
    simp only [Site.funds,hs.vx,hs.vy]
  have hc : priorCost D 0 12 9 W j (vertexCode (i,c,t)) =
      priorCost E 0 12 9 W j (vertexCode (i,c,t)) := by
    have eq : D.shortPrice 0 = E.shortPrice 0 := by
      funext k p u v z x
      simp only [Site.shortPrice,hs.vx,hs.vy]
    simp only [priorCost,shortPeak,short,Site.shortBound,eq]
  rw [he]
  exact ⟨(h i c t).1,(full_le_prior D 0 12 9 W j l _).trans (hc.le.trans (h i c t).2)⟩

def PrimaryKey15 (F : Frame) (v : Row × VertY) (j : Quad) :=
  Prior15 F v j ∨ ∀ D : Site F, (D.row,D.col,D.bl) = v → ∀ l : Quad, Paid15 D j l

def Primary15 : Prop :=
  ∀ b r c (ha : (b,r,c) ∈ forms), ∀ (v : Fin 140) (j : Fin 280),
    PrimaryKey15 (canonicalFrame b r c ha) (vertexCode.symm v) (quadCode.symm j)

theorem certificate_of_primary (h : Primary15) : Certificate15 := by
  intro b r c ha D j l
  have hh := h b r c ha (vertexCode (D.row,D.col,D.bl)) (quadCode j)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hh
  exact hh.elim (paid_prior D j l) (fun hs => hs D rfl l)

theorem direct_of_primary (h : Primary15) : Direct14 :=
  direct_of_certificate (certificate_of_primary h)

theorem rank_ten_of_primary (h : Primary15)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_certificate (certificate_of_primary h) c

end
end OddCoverGroups
#print axioms OddCoverGroups.full_le_prior
#print axioms OddCoverGroups.paid_prior
#print axioms OddCoverGroups.direct_of_primary
#print axioms OddCoverGroups.rank_ten_of_primary
#check OddCoverGroups.rank_ten_of_primary
