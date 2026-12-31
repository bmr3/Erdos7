import DirectMove20
import Later18

/-! Within each conditioned direct entry, rows may be interchanged when
the missing cell, the first mark and the leading site are fixed and all
active knob weights agree. The upper bound compared with the shared bill
is the minimum of the original ceilings in that row class. -/
namespace OddCoverDirect20
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverInteger
  OddCoverCoarse OddCoverSlots OddCoverSummary OddCoverSecondary OddCoverVectors
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

abbrev Source20 := OddCoverReserve.Entry

def field (F : Frame) (e : Source20) (i : Row) (c : Col) (k : Fin 3) :=
  if (branch i,c) = (F.b,0) then 0 else e.w (F.idx (i,c)) k.val

def signature (a : Entry) (i : Row) :=
  (branch i, i == (shapeOf a).r, i == (markOf a).2.1, i == (leadOf a).1)

def same (a : Entry) (e : Source20) (i j : Row) :=
  signature a i == signature a j &&
    (List.finRange 4).all fun c => (List.finRange 3).all fun k =>
      field (shapeOf a) e i c k == field (shapeOf a) e j c k

lemma same_iff (a : Entry) (e : Source20) (i j : Row) :
    same a e i j = true ↔ signature a i = signature a j ∧
    field (shapeOf a) e i = field (shapeOf a) e j := by
  simp only [same,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_finRange,true_implies]
  exact and_congr_right' ⟨fun h => funext fun c => funext (h c),fun h c k => by rw [h]⟩

def keep (a : Entry) (e : Source20) :=
  (List.finRange 5).filter fun i =>
    !((List.finRange 5).any fun j => decide (j < i) && same a e i j)

lemma keep_iff (a : Entry) (e : Source20) (i : Row) :
    i ∈ keep a e ↔ ∀ j, same a e i j = true → i ≤ j := by
  simp only [keep,List.mem_filter,List.mem_finRange,true_and,Bool.not_eq_true',
    ← Bool.not_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h j hj => le_of_not_gt fun he => h ⟨j,he,hj⟩,
    fun h ⟨j,he,hj⟩ => (not_le_of_gt he) (h j hj)⟩

lemma keep_unique (a : Entry) (e : Source20) : (keep a e).Nodup :=
  (List.nodup_finRange 5).filter _

def pool (a : Entry) (e : Source20) (i : Row) := univ.filter fun j => same a e i j

lemma in_pool (a : Entry) (e : Source20) (i : Row) : i ∈ pool a e i := by
  simp [pool,same_iff]

lemma rep (a : Entry) (e : Source20) (i : Row) :
    ∃ j ∈ keep a e, i ∈ pool a e j := by
  let j := (pool a e i).min' ⟨i,in_pool a e i⟩
  have hj : j ∈ pool a e i := min'_mem _ _
  obtain ⟨h₁,h₂⟩ := (same_iff ..).mp (mem_filter.mp hj).2
  refine ⟨j,(keep_iff ..).mpr ?_,mem_filter.mpr ⟨mem_univ _,(same_iff ..).mpr ⟨h₁.symm,h₂.symm⟩⟩⟩
  intro l hl
  obtain ⟨k₁,k₂⟩ := (same_iff ..).mp hl
  exact min'_le (pool a e i) l (mem_filter.mpr ⟨mem_univ _,
    (same_iff ..).mpr ⟨h₁.trans k₁,h₂.trans k₂⟩⟩)

lemma fix_swap {i j t : Row} (h : (i == t) = (j == t)) : Equiv.swap i j t = t := by
  by_cases hi : i = t
  · subst i
    have hj : j = t := by simpa using h.symm
    simp [hj]
  have hj : j ≠ t := by intro e; subst j; exact hi (by simpa using h)
  exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)

lemma swap_preserves {α : Type} {i j : Row} (f : Row → α) (h : f i = f j) (r : Row) :
    f (Equiv.swap i j r) = f r := by
  by_cases hi : r = i
  · subst r; rw [Equiv.swap_apply_left,h]
  by_cases hj : r = j
  · subst r; rw [Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

def directBill (a : Entry) (e : Source20) (t : Places) :=
  let p := OddCoverVectors.weights (shapeOf a) e
  let q := markOf a
  let A := priceTable (directRule18 (shapeOf a) q) p rates16
  let M := massTable rates16 (used (shapeOf a) p)
  billN (leadingSite (shapeOf a) (leadOf a)) 0 12 9 (vertexCode t) A M q none

theorem bill_rows {a : Entry} {e : Source20} {i j : Row}
    (h : same a e i j = true) (v : VertY) :
    directBill a e (i,v) = directBill a e (j,v) := by
  let F := shapeOf a
  let p := OddCoverVectors.weights F e
  let q := markOf a
  let l := leadOf a
  obtain ⟨hs,hf⟩ := (same_iff ..).mp h
  simp only [signature,Prod.mk.injEq] at hs
  have hb : ∀ r, branch (Equiv.swap i j r) = branch r := swap_preserves branch hs.1
  have hr : Equiv.swap i j F.r = F.r := fix_swap hs.2.1
  have ha (x : Row) : Equiv.swap i j x = F.r ↔ x = F.r :=
    (congrArg (fun z => Equiv.swap i j x = z) hr.symm).to_iff.trans
      (Equiv.swap i j).injective.eq_iff
  let T : Reorder F :=
    { rows := Equiv.swap i j
      cols := Equiv.refl _
      blocks := Equiv.refl _
      side := hb
      active := by
        rintro ⟨x,c⟩
        simp only [Frame.active,cells,mem_filter,mem_univ,true_and,hb,Equiv.refl_apply,
          ne_eq,Prod.mk.injEq,ha]
      block := by
        rintro ⟨x,c⟩ _
        simp only [Frame.block,hb,Equiv.refl_apply] }
  have hl : T.v16 l = l := Prod.ext (fix_swap hs.2.2.2) rfl
  have hq : T.q16 q = q := Prod.ext rfl (Prod.ext (fix_swap hs.2.2.1) rfl)
  have hv : T.v16 (i,v) = (j,v) := Prod.ext (Equiv.swap_apply_left ..) rfl
  have he (z : Grid) (hz : z ∈ F.active) : p z = field F e z.1 z.2 := by
    funext k
    rw [show p = OddCoverVectors.weights F e by rfl,OddCoverVectors.weights,if_pos hz,field,if_neg (mem_filter.mp hz).2.1]
  have hp (z : Grid) (hz : z ∈ F.active) : p (T.grid z) = p z := by
    rw [he (T.grid z) ((T.active z).mpr hz),he z hz]
    exact congrFun (swap_preserves (field F e) hf z.1) z.2
  let A := priceTable (directRule18 F q) p rates16
  have h₁ (b : Bool) (z : Grid) (hz : z ∈ F.active) :
      firstPrice b p (T.grid z) = firstPrice b p z := by
    funext n
    simp only [firstPrice,firstHinges,Hinges.cost,hp z hz]
  have h₂ (r : Profile15) (z : Grid) (hz : z ∈ F.active) : A.rest r (T.grid z) = A.rest r z := by
    have hs' : q.score F (T.grid z) = q.score F z := by
      have eq := score_move T q z hz
      rwa [hq] at eq
    have hx : (directRule18 F q).x (T.grid z) = (directRule18 F q).x z := Fin.ext hs'
    funext n
    simp only [A,priceTable,Hinges.cost,Rates.prices,hx,hp z hz]
    rfl
  have H := bill_move T l (i,v) 12 9 A (massTable rates16 (used F p)) q
    (h₁ false) (h₁ true) h₂
  rw [hl,hq,hv] at H
  exact H

def classCap (a : Entry) (e : Source20) (i : Row) (v : VertY) :=
  (pool a e i).inf' ⟨i,in_pool a e i⟩ (fun j => OddCoverVectors.cap a (j,v))

def Reduced (a : Entry) (e : Source20) : Prop :=
  ∀ i ∈ keep a e, ∀ v : VertY, directBill a e (i,v) ≤ classCap a e i v

theorem reduced_iff (a : Entry) (e : Source20) : Reduced a e ↔ DirectCap18 a e := by
  constructor
  · intro h
    rintro ⟨i,v⟩
    obtain ⟨j,hj,hi⟩ := rep a e i
    have hb := (h j hj v).trans (Finset.inf'_le (fun k => OddCoverVectors.cap a (k,v)) hi)
    rw [bill_rows (mem_filter.mp hi).2] at hb
    exact hb
  · intro h i _ v
    apply Finset.le_inf'
    intro j hj
    exact (bill_rows (i:=i) (j:=j) (a:=a) (e:=e) (mem_filter.mp hj).2 v).le.trans (h (j,v))

end
end OddCoverDirect20
#print axioms OddCoverDirect20.bill_rows
#print axioms OddCoverDirect20.reduced_iff
