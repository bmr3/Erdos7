import Positive19

/-! Exact restriction of every continuation maximum used in TableCaps18.
The independent profiles can select a shape code outside reps18, so they
have their own six certified maps. All counts are for individual marks,
before any reuse of the values of rawShort across marks. -/
namespace OddCoverRows18
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
attribute [local irreducible] reps18 maps18 groups17

def plain19 : List (ℕ × ℕ) :=
  [(0,0x36c09200db01b6036c9), (560,0x36c09200db01b6036c9),
   (1120,0x24894912db252442489), (1680,0x24894912db252442489),
   (2240,0x36c09200db01b6036c9), (2800,0x24894912db252442489)]

theorem plain_keys19 : (plain19.map Prod.fst).toFinset = (range 6).image (560 * ·) := by
  have h : plain19.map Prod.fst = (List.range 6).map (560 * ·) := by decide +kernel
  ext g
  simp only [h,List.mem_toFinset,List.mem_map,List.mem_range,mem_image,mem_range]

theorem plain_allowed19 : (plain19.all fun z => allowed z.1 z.2) = true := by
  decide +kernel

def plans19 (r : Profile15) := if fixed18 r then plain19 else maps18

theorem plan_keys19 (r : Profile15) : ((plans19 r).map Prod.fst).toFinset = keys18 r := by
  unfold plans19 keys18
  split
  · exact plain_keys19
  · rw [map_keys]

theorem plan_nodup19 (r : Profile15) : ((plans19 r).map Prod.fst).Nodup := by
  unfold plans19
  split
  · exact show (plain19.map Prod.fst).Nodup by decide +kernel
  · rw [map_keys]
    exact reps18_nodup

theorem valid_plan19 {r : Profile15} {g w : ℕ} (hw : (g,w) ∈ plans19 r) :
    allowed g w = true := by
  unfold plans19 at hw
  split at hw
  · exact List.all_eq_true.mp plain_allowed19 (g,w) hw
  · exact List.all_eq_true.mp map_allowed (g,w) hw

theorem substitute19 {r : Profile15} {g w : ℕ} (hw : (g,w) ∈ plans19 r) (x i : Row)
    (hi : i ∉ (kept w x).toFinset) :
    moveTo w x i ∈ (kept w x).toFinset ∧ Dominates g x i (moveTo w x i) := by
  have h := valid_plan19 hw
  simp only [allowed,List.all_eq_true,List.mem_finRange,true_implies,
    Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq] at h
  simp only [kept,List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,beq_iff_eq] at hi ⊢
  rcases h x i with he|⟨⟨⟨he,hx⟩,hb⟩,hc⟩
  · exact (hi he.symm).elim
  · exact ⟨he,by simpa using hx,hb,hc⟩

def candidates19 (w : ℕ) (p : Places) : Finset Quad :=
  (univ : Finset (Fin 2)) ×ˢ ((kept w p.1).toFinset ×ˢ (univ : Finset VertY))

theorem on_plan19 {r : Profile15} {g w : ℕ} (hw : (g,w) ∈ plans19 r)
    (p : Places) :
    continuation18 g r p =
      (candidates19 w p).sup
        (fun q => rawShort (frame16 (g/560)) 12 9 (tariff18 g (frame16 (g/560)) r) q p) := by
  have hc : candidates19 w p = univ.filter fun q : Quad => q.2.1 ∈ (kept w p.1).toFinset := by
    ext q
    simp [candidates19]
  rw [hc]
  apply prune_six
  intro i hi
  obtain ⟨hj,hd⟩ := substitute19 hw p.1 i hi
  have ht := curve_prices (OddCoverRows19.curves19 r) g p
  exact ⟨_,hj,hd.2.1,ht _ _ (by intro he; apply hi; rw [he]; exact hj) hd⟩

/-- Each comparison has one specified continuation price, place and mark. -/
def LocalCaps19 (B : Profile15 → ℕ → Places → ℕ) : Prop :=
  ∀ r, ∀ z ∈ plans19 r, ∀ p, ∀ q ∈ candidates19 z.2 p,
    rawShort (frame16 (z.1/560)) 12 9 (tariff18 z.1 (frame16 (z.1/560)) r) q p ≤ B r z.1 p

theorem local_iff19 (B : Profile15 → ℕ → Places → ℕ) :
    LocalCaps19 B ↔ (∀ r, ∀ j ∈ keys18 r, ∀ p, continuation18 j r p ≤ B r j p) := by
  constructor
  · intro h r j hj p
    rw [← plan_keys19,List.mem_toFinset] at hj
    obtain ⟨⟨g,w⟩,hw,hg⟩ := List.mem_map.mp hj
    change g = j at hg
    subst j
    rw [on_plan19 hw]
    exact Finset.sup_le (h r (g,w) hw p)
  · rintro h r ⟨g,w⟩ hw p q hq
    have hg : g ∈ keys18 r := by
      rw [← plan_keys19,List.mem_toFinset]
      exact List.mem_map.mpr ⟨(g,w),hw,rfl⟩
    have hb := h r g hg p
    rw [on_plan19 hw] at hb
    exact le_trans (Finset.le_sup (f := fun q => rawShort (frame16 (g/560)) 12 9
      (tariff18 g (frame16 (g/560)) r) q p) hq) hb

def TableCaps19 : Prop :=
  ∃ B : Profile15 → ℕ → Places → ℕ,
    LocalCaps19 B ∧
    ∀ g ∈ groups17, ∀ p : Places,
      let F := frame16 (g/560)
      rawShort F 12 9 (firstPrice false mainW) (decodeQ16 (g/2%280)) p +
        rawPeak F 12 9 (firstPrice true mainW) p +
        (∑ r, B r (address18 g r) p) + tailBill F.active.card 12 9 1377820778 ≤ ceilingCost g p

theorem table_iff19 : TableCaps18 ↔ TableCaps19 := by
  unfold TableCaps18 TableCaps19
  exact exists_congr fun B => and_congr_left' (local_iff19 B).symm

theorem cost_iff19 : CostCaps17 rates16 ↔ TableCaps19 :=
  tables18_iff.trans table_iff19

/-- Count comparisons in LocalCaps19. By plan_keys19 and plan_nodup19,
each continuation address occurs exactly once in the corresponding list. -/
def jobs19 (L : List (ℕ × ℕ)) : ℕ :=
  (L.map fun z => ∑ p : Places, (candidates19 z.2 p).card).sum

def weight19 (w : ℕ) : ℕ := ((List.finRange 5).map fun x => (kept w x).length).sum

theorem candidate_count19 (w : ℕ) (p : Places) :
    (candidates19 w p).card = 56 * (kept w p.1).length := by
  have h : (kept w p.1).Nodup := (List.nodup_finRange 5).filter _
  simp only [candidates19,card_product,card_univ,List.toFinset_card_of_nodup h]
  rw [show Fintype.card VertY = 28 by simp [VertY,Col,OddCoverShape.Block],Fintype.card_fin]
  omega

theorem one_table19 (w : ℕ) :
    (∑ p : Places, (candidates19 w p).card) = 1568 * weight19 w := by
  rw [Fintype.sum_prod_type,weight19,
    ← List.sum_toFinset (fun x => (kept w x).length) (List.nodup_finRange 5),
    List.toFinset_finRange,mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  simp only [candidate_count19,sum_const,card_univ,smul_eq_mul,
    show Fintype.card VertY = 28 by simp [VertY,Col,OddCoverShape.Block]]
  omega

theorem jobs_formula19 (L : List (ℕ × ℕ)) :
    jobs19 L = 1568 * (L.map fun z => weight19 z.2).sum := by
  unfold jobs19
  induction L with
  | nil => simp
  | cons z L ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,one_table19,Nat.mul_add]

theorem jobs_maps19 : jobs19 maps18 = 3775744 := by
  rw [jobs_formula19]
  unfold weight19
  rw [map_count]

theorem jobs_plain19 : jobs19 plain19 = 98784 := by
  rw [jobs_formula19]
  have h : (plain19.map fun z => weight19 z.2).sum = 63 := by decide +kernel
  rw [h]

lemma sum_plans19 {R A : Type} [Fintype R] (f : R → Bool) (a b : A) (J : A → ℕ)
    (hr : Fintype.card R = 39) (hf : (∑ r, if f r then 1 else 0 : ℕ) = 12) :
    (∑ r : R, J (if f r then a else b)) = 12 * J a + 27 * J b := by
  have he (r : R) :
      J (if f r then a else b) + J b * (if f r then 1 else 0) =
        J b + J a * (if f r then 1 else 0) := by
    split <;> simp [Nat.add_comm]
  have h := sum_congr (s₁ := univ) rfl (fun r _ => he r)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hf,sum_const,card_univ,hr,smul_eq_mul] at h
  omega

theorem jobs_total19 : (∑ r : Profile15, jobs19 (plans19 r)) = 103130496 := by
  unfold plans19
  rw [sum_plans19 fixed18 plain19 maps18 jobs19 profiles_card fixed18_count,
    jobs_plain19,jobs_maps19]

theorem jobs_saved19 :
    tables18.card * Fintype.card Places * Fintype.card Quad -
      (∑ r : Profile15, jobs19 (plans19 r)) = 118780704 := by
  rw [jobs_total19,tables18_count]
  simp [Places,Quad,Row,VertY,Col,OddCoverShape.Block]

end
end OddCoverRows18
#print axioms OddCoverRows18.plain_allowed19
#print axioms OddCoverRows18.plan_nodup19
#print axioms OddCoverRows18.on_plan19
#print axioms OddCoverRows18.local_iff19
#print axioms OddCoverRows18.cost_iff19
#print axioms OddCoverRows18.jobs_total19
#print axioms OddCoverRows18.jobs_saved19
