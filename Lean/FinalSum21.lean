import LedgerTest21
import Tasks20
import MargData17

/-! Explicit witnesses for the final addition. The budget for a normalized
vertex is the least proposal among all vertices mapped to it. Hence the
restored budget is bounded by the original slot even if the supplied data
are not constant on an orbit. No price or peak estimates are assumed here. -/
namespace OddCoverSum21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverPacked OddCoverClosure20
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 18000
attribute [local irreducible] looseWord20 selected20 reps18 highWord high32 lowWord select

lemma position (p : Places) : index p < 140 := by
  unfold index
  omega

lemma shape_lt {g : ℕ} (hg : g ∈ groups17) : g/560 < 6 := by
  have h : g < 3360 := members_lt hg
  omega

def tagsLight : List (Fin 7 × Fin 7) :=
  [(1,1),(0,1),(2,2),(0,2),(1,2),(3,3),(0,3),(1,3),(2,3),
   (4,4),(0,4),(1,4),(2,4),(3,4),(5,5),(0,5),(1,5),(2,5),(3,5),(4,5),
   (6,6),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)]

def tagsRest : List Residual :=
  [(false,0),(false,1),(false,2),(false,3),(false,4),(false,5),
   (true,0),(true,1),(true,2),(true,3),(true,4),(true,5)]

def residualTag (t : Residual) := 128 + 6*t.1.toNat + t.2.val

def tag : Profile15 → ℕ
  | .inl v => tagMask v.val
  | .inr t => residualTag t

def label (r : Profile15) := (tag r,fixed18 r)

lemma tags_ok : tags = (tagsLight.map fun p => (pairMask p,pairMask p % 2 == 1)) ++
    (tagsRest.map fun t => (residualTag t,t.1)) := by decide +kernel

lemma sum_tags (f : ℕ × Bool → ℕ) :
    (∑ r : Profile15, f (label r)) = (tags.map f).sum := by
  have hl : tagsLight.Nodup ∧ tagsLight.toFinset = lightPairs := by decide +kernel
  have hr : tagsRest.Nodup ∧ tagsRest.toFinset = univ := by decide +kernel
  have he : (∑ v : ↥lightTags, f (label (.inl v))) =
      ∑ p ∈ lightPairs, f (pairMask p,pairMask p % 2 == 1) := by
    change (∑ v : ↥lightTags, f (tagMask v.val,tagMask v.val % 2 == 1)) = _
    rw [sum_coe_sort lightTags (fun v => f (tagMask v,tagMask v % 2 == 1)),lightTags,
      sum_image lightPairs_inj]
    simp only [tagMask_eq]
  rw [Fintype.sum_sum_type,he,tags_ok,List.map_append,List.sum_append,
    List.map_map,List.map_map,← List.sum_toFinset _ hl.1,← List.sum_toFinset _ hr.1,hl.2,hr.2]
  rfl

private lemma lane_bound (w : ℕ) {i : ℕ} (hi : i < 140) :
    slot (protect w) i ≤ 137438953471 := by
  unfold protect
  rw [slot_and,fill_ok (2^37-1) (by decide +kernel) hi]
  exact Nat.and_le_right

private lemma fields (l : List ℕ) (hl : l.length ≤ 42) (i : ℕ) (hi : i < 140) :
    slot ((l.map protect).sum) i = (l.map fun x => slot (protect x) i).sum ∧
      slot ((l.map protect).sum) i ≤ l.length * 137438953471 := by
  induction l generalizing i with
  | nil => simp [slot]
  | cons x l ih =>
    rw [List.length_cons] at hl
    have hh (k : ℕ) (hk : k < 140) := ih (by omega) k hk
    have ha (j : ℕ) (hj : j ≤ i) :
        slot (protect x) j + slot ((l.map protect).sum) j < B := by
      have h := lane_bound x (hj.trans_lt hi)
      have e := (hh _ (hj.trans_lt hi)).2
      unfold B
      omega
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,slot_add ha]
    refine ⟨congrArg (_ + ·) (hh i hi).1,?_⟩
    have h := lane_bound x hi
    have e := (hh i hi).2
    omega

def value (w : ℕ) (p : Places) := slot (protect w) (index p)

def low (g : ℕ) := value (lowWord g)
def high (g : ℕ) := value (highWord (g/560))

def allowance (r : Profile15) (j : ℕ) := value (word (tag r) j)

def budget (r : Profile15) (j : ℕ) (p : Places) :=
  univ.inf' (univ_nonempty : (univ : Finset Places).Nonempty) fun q =>
    allowance r j (if OddCoverCols20.normalize j q = p then q else p)

theorem restore_le (r : Profile15) (j : ℕ) (p : Places) :
    OddCoverCols20.restore budget r j p ≤ allowance r j p := by
  let f (q : Places) := allowance r j
    (if OddCoverCols20.normalize j q = OddCoverCols20.normalize j p then q
      else OddCoverCols20.normalize j p)
  have h := Finset.inf'_le f (mem_univ p)
  have he : f p = allowance r j p := by
    unfold f
    rw [if_pos rfl]
  exact h.trans he.le

theorem budget_iff (r : Profile15) (j : ℕ) (p : Places)
    (hp : OddCoverCols20.normalize j p = p) (n : ℕ) :
    n ≤ budget r j p ↔ ∀ q, OddCoverCols20.normalize j q = p → n ≤ allowance r j q := by
  constructor
  · rintro h q rfl
    exact h.trans (restore_le r j q)
  · intro h
    unfold budget
    apply Finset.le_inf'
    intro q _
    split
    · next hq => exact h q hq
    · exact h p hp

private lemma unpacked :
    ∀ s : Fin 6, OddCoverPacked.checked (fun i =>
      slot (protect (highWord s.val)) i == OddCoverAxes.unpack (high32 s.val) i) 140 = true :=
  by decide +kernel

theorem high_eq (g : ℕ) (hg : g ∈ groups17) (p : Places) :
    high g p = OddCoverAxes.unpack (high32 (g/560)) (index p) :=
  eq_of_beq (checked_true (unpacked ⟨g/560,shape_lt hg⟩) (position p))

private lemma tail_ok : ∀ s : Fin 6, fillCheck (tail s.val) = true ∧
    protect (fill (tail s.val)) = fill (tail s.val) ∧
    tail s.val = tailBill (if (frame16 s.val).b = 0 then 17 else 16) 12 9 1377820778 :=
  by decide +kernel

lemma tail_eq (g : ℕ) (hg : g ∈ groups17) (p : Places) :
    value (fill (tail (g/560))) p =
      tailBill (frame16 (g/560)).active.card 12 9 1377820778 := by
  obtain ⟨hc,hp,ht⟩ := tail_ok ⟨g/560,shape_lt hg⟩
  rw [value,hp,fill_ok _ hc (position p),ht,Frame.active,form_size _ _ _ (frame16 (g/560)).form]

theorem allowance_sum (g : ℕ) (p : Places) :
    (∑ r, allowance r (address18 g r) p) = (tags.map (fun t => value (atTag g t) p)).sum :=
  by
    rw [← sum_tags (fun t => value (atTag g t) p)]
    exact sum_congr rfl (fun r _ => rfl)

private lemma arrange (a b c d : ℕ) : a + b + c + d = a + (b + (d+c)) := by omega

theorem sum_eq (g : ℕ) (hg : g ∈ groups17) (p : Places) :
    low g p + high g p + (∑ r, allowance r (address18 g r) p) +
      tailBill (frame16 (g/560)).active.card 12 9 1377820778 = looseCost20 g p := by
  have hc : ((items g).map protect).sum = looseWord20 g :=
    eq_of_beq (List.all_eq_true.mp OddCoverSum21.checked g hg)
  have hl : (items g).length ≤ 42 := by
    simp only [items,List.length_cons,List.length_map,show tags.length = 39 by decide +kernel]
    decide
  rw [looseCost20,← hc,(fields _ hl _ (position p)).1,allowance_sum,← tail_eq g hg p]
  simp only [items,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,low,high,value]
  exact arrange _ _ _ _

theorem final_sum : SumTest low high budget := by
  intro g hg p
  rw [← sum_eq g hg p]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (sum_le_sum (fun r _ => restore_le r _ p))) le_rfl

theorem tasks (hl : OddCoverLow20.Reduced low) (hc : Common budget) (hs : Separate budget) :
    Tasks high low budget := ⟨hl,hc,hs,final_sum⟩

end
end OddCoverSum21
#print axioms OddCoverSum21.high_eq
#print axioms OddCoverSum21.sum_eq
#print axioms OddCoverSum21.final_sum
#print axioms OddCoverSum21.tasks
