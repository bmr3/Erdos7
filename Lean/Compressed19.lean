import Restricted19

/-! Reindex each pruned continuation by mark and share the layer sums
along the surviving vertex axes. A mark contributes its column and
tail entries only once, whatever the number of rows retaining it. -/
namespace OddCoverRows18
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
attribute [local irreducible] reps18 maps18 groups17

def used19 (w : ℕ) : List Row :=
  (List.finRange 5).filter fun i =>
    (List.finRange 5).any fun x => moveTo w x i == i

def marks19 (w : ℕ) : Finset Quad :=
  (univ : Finset (Fin 2)) ×ˢ ((used19 w).toFinset ×ˢ (univ : Finset VertY))

def live19 (w : ℕ) (q : Quad) : Finset Row :=
  univ.filter fun x => q.2.1 ∈ (kept w x).toFinset

theorem mem_marks19 (q : Quad) (w : ℕ) :
    q ∈ marks19 w ↔ ∃ x, q.2.1 ∈ (kept w x).toFinset := by
  simp [marks19,used19,kept,List.any_eq_true,List.mem_finRange]

theorem mem_live19 (w : ℕ) (q : Quad) (x : Row) (y : VertY) :
    q ∈ marks19 w ∧ x ∈ live19 w q ↔ q ∈ candidates19 w (x,y) := by
  simp only [mem_marks19,live19,candidates19,mem_filter,mem_product,mem_univ,
    true_and,and_true]
  exact ⟨And.right,fun h => ⟨⟨x,h⟩,h⟩⟩

def cache19 (r : Profile15) (g : ℕ) (q : Quad) : Slices :=
  let F := frame16 (g/560)
  cut 1 11 8 (coarseLayer (early F) (tariff18 g F r) q)

def CachedCaps19 (B : Profile15 → ℕ → Places → ℕ) : Prop :=
  ∀ r, ∀ z ∈ plans19 r, ∀ q ∈ marks19 z.2, ∀ x ∈ live19 z.2 q, ∀ y,
    (cache19 r z.1 q).eval (x,y) ≤ B r z.1 (x,y)

theorem cached_iff19 (B : Profile15 → ℕ → Places → ℕ) :
    CachedCaps19 B ↔ LocalCaps19 B := by
  constructor
  · rintro h r z hz ⟨x,y⟩ q hq
    obtain ⟨hm,hx⟩ := (mem_live19 z.2 q x y).mpr hq
    rw [OddCoverAxes.rawShort_eq]
    exact h r z hz q hm x hx y
  · intro h r z hz q hm x hx y
    have hq := (mem_live19 z.2 q x y).mp ⟨hm,hx⟩
    simpa only [OddCoverAxes.rawShort_eq,cache19] using h r z hz (x,y) q hq

def CachedTables19 : Prop :=
  ∃ B : Profile15 → ℕ → Places → ℕ,
    CachedCaps19 B ∧
    ∀ g ∈ groups17, ∀ p : Places,
      let F := frame16 (g/560)
      rawShort F 12 9 (firstPrice false mainW) (decodeQ16 (g/2%280)) p +
        rawPeak F 12 9 (firstPrice true mainW) p +
        (∑ r, B r (address18 g r) p) + tailBill F.active.card 12 9 1377820778 ≤ ceilingCost g p

theorem cached_tables19 : TableCaps19 ↔ CachedTables19 := by
  unfold TableCaps19 CachedTables19
  exact exists_congr fun B => and_congr_left' (cached_iff19 B).symm

theorem cached_cost19 : CostCaps17 rates16 ↔ CachedTables19 :=
  cost_iff19.trans cached_tables19

/-- Layer entries required by the four slices of each retained mark.
For each live vertex row, store 28 corners and eight horizontal terms.
Across the entire mark, store 28 sums of eleven terms and one 11 by 8 tail. -/
def entries19 (w : ℕ) : ℕ :=
  ∑ q ∈ marks19 w, ((28 + 8) * (live19 w q).card + (28 * 11 + 11 * 8))

theorem marks_count19 (w : ℕ) :
    (marks19 w).card = 56 * (used19 w).length := by
  have h : (used19 w).Nodup := (List.nodup_finRange 5).filter _
  simp only [marks19,card_product,card_univ,List.toFinset_card_of_nodup h]
  rw [show Fintype.card VertY = 28 by simp [VertY,Col,OddCoverShape.Block],Fintype.card_fin]
  omega

theorem live_count19 (w : ℕ) :
    (∑ q ∈ marks19 w, (live19 w q).card) = 56 * weight19 w := by
  simp only [live19,card_filter]
  rw [sum_comm,weight19,
    ← List.sum_toFinset (fun x => (kept w x).length) (List.nodup_finRange 5),
    List.toFinset_finRange,mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  have he : ((marks19 w).filter fun q => q.2.1 ∈ (kept w x).toFinset) =
      candidates19 w (x,0,0) := by
    ext q
    rw [← mem_live19]
    simp only [live19,mem_filter,mem_univ,true_and]
  rw [← card_filter,he]
  exact candidate_count19 w (x,0,0)

theorem entries_formula19 (w : ℕ) :
    entries19 w = 2016 * weight19 w + 22176 * (used19 w).length := by
  rw [entries19,sum_add_distrib,← mul_sum,live_count19,sum_const,marks_count19,smul_eq_mul]
  omega

def layers19 (L : List (ℕ × ℕ)) := (L.map fun z => entries19 z.2).sum

theorem layers_formula19 (L : List (ℕ × ℕ)) :
    layers19 L = 2016 * (L.map fun z => weight19 z.2).sum +
      22176 * (L.map fun z => (used19 z.2).length).sum := by
  unfold layers19
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,entries_formula19]
    omega

theorem used_maps19 : (maps18.map fun z => (used19 z.2).length).sum = 857 := by
  decide +kernel

theorem layers_maps19 : layers19 maps18 = 23859360 := by
  have hw : (maps18.map fun z => weight19 z.2).sum = 2408 := map_count
  rw [layers_formula19,hw,used_maps19]

theorem layers_plain19 : layers19 plain19 = 659232 := by
  rw [layers_formula19]
  decide +kernel

theorem layers_total19 : (∑ r : Profile15, layers19 (plans19 r)) = 652113504 := by
  unfold plans19
  rw [sum_plans19 fixed18 plain19 maps18 layers19 profiles_card fixed18_count,
    layers_plain19,layers_maps19]

theorem layers_saved19 :
    tables18.card * Fintype.card Quad * OddCoverAxes.cost 1 11 8 -
      (∑ r : Profile15, layers19 (plans19 r)) = 260892576 := by
  rw [layers_total19,tables18_count,cost_exact.1]
  simp [Quad,Row,VertY,Col,OddCoverShape.Block]

end
end OddCoverRows18
#print axioms OddCoverRows18.cached_iff19
#print axioms OddCoverRows18.cached_cost19
#print axioms OddCoverRows18.layers_total19
#print axioms OddCoverRows18.layers_saved19
