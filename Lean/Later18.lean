import Grouped18

/-! Reduce the direct tests to the leading site and the ordinary tests to
the aligned list of 1900 entries. A source need only pay for its own key. -/
namespace OddCoverVectors
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverSecondary
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
attribute [local irreducible] vectorMain vectorMiddle vectorLeaf ordinaryRows middleRows
  OddCoverReserve.ordinary OddCoverReserve.rowsOrd

variable {a : Entry} {e : OddCoverReserve.Entry} {w : ℕ}

def directRule18 (F : Frame) (q : Quad) :=
  scores18 (fun z => ⟨q.score F z,Nat.lt_succ_of_le (q.score_le F z)⟩) (fun _ => 0)

def DirectCap18 (a : Entry) (e : OddCoverReserve.Entry) : Prop :=
  let p := weights (shapeOf a) e
  let q := markOf a
  let A := priceTable (directRule18 (shapeOf a) q) p rates16
  let M := massTable rates16 (used (shapeOf a) p)
  ∀ t : Places, billN (leadingSite (shapeOf a) (leadOf a)) 0 12 9
    (vertexCode t) A M q none ≤ cap a t

theorem directCap18_iff (h : Source a e w) : DirectCap18 a e ↔ DirectCap a e w h := by
  let p := weights (shapeOf a) e
  let q := markOf a
  have eq : priceTable (basicRule (shapeOf a) q 1 p h.small) p rates16 =
      priceTable (directRule18 (shapeOf a) q) p rates16 :=
    table_scores18 _ _
  unfold DirectCap
  dsimp only
  rw [eq]
  constructor
  · intro hc D hd t
    let E := leadingSite (shapeOf a) (leadOf a)
    change (D.row,D.col,D.bl) = (E.row,E.col,E.bl) at hd
    simp only [Prod.mk.injEq] at hd
    have hs : SameSite 0 D E := ⟨hd.1,hd.2.1,hd.2.2,by omega,by omega⟩
    rw [same_bill18 hs]
    exact hc t
  · intro hc
    exact hc (leadingSite (shapeOf a) (leadOf a)) rfl

def pairedMain18 := vectorMain.zip (OddCoverReserve.ordinary.zip OddCoverReserve.rowsOrd)

lemma pairedMain18_count : pairedMain18.length = 1900 := by
  have h := congrArg List.length ordinary_funds
  simp only [List.length_map] at h
  rw [pairedMain18,List.length_zip,← h, Nat.min_self,vector_counts.2.1]

lemma aligned18 {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β}
    {x : α} (h : xs.map f = ys.map g) (hx : x ∈ xs) :
    ∃ y, (x,y) ∈ xs.zip ys ∧ y ∈ ys ∧ f x = g y := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  have h' := congrArg (fun l : List γ => l[i]?) h
  simp only [List.getElem?_map,hi,Option.map_some] at h'
  cases hy : ys[i]? with
  | none => simp [hy] at h'
  | some y =>
    rw [hy,Option.map_some] at h'
    exact ⟨y,List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hi,hy⟩),
      List.mem_of_getElem? hy,Option.some.inj h'⟩

theorem paired_source18 (ha : a ∈ vectorMain) :
    ∃ e w, (a,e,w) ∈ pairedMain18 ∧ Source a e w := by
  obtain ⟨⟨e,w⟩,hp,hw,hs⟩ := aligned18 ordinary_funds ha
  simp only [stamped,stampWord,Prod.mk.injEq] at hs
  obtain ⟨hc,hj,hf,hh,hl,hv⟩ := zip_valid hw
  have hk := hs.1
  unfold OddCoverReserve.tag at hk
  exact ⟨e,w,hp,by omega,hc,by omega,hh,hl,hv,fun i => by rw [hs.2,readFunds i.isLt]⟩

theorem later_bounds_count18 :
    (vectorMiddle.length + pairedMain18.length + columns18.length) * 140 = 495180 := by
  rw [vector_counts.1,pairedMain18_count,columns18_count]

structure Later18 : Prop where
  middle : ∀ a ∈ vectorMiddle, DirectCap18 a (midEntry a.info.key)
  ordinary : ∀ a e w, (a,e,w) ∈ pairedMain18 → DirectCap18 a e
  secondary : GroupedCaps18

theorem checks_of_later18 (initial : OddCoverPacked.CostCaps17 rates16) (h : Later18) :
    Checks16 rates16 := by
  refine ⟨OddCoverPacked.initial_of_costs initial,?_,?_,
    leaf_paid (leafCaps_of_columns18 (grouped_iff_columns18.mp h.secondary))⟩
  · intro x hx
    obtain ⟨a,ha,he,hu⟩ := middle_attained hx
    have hs := source_middle ha
    exact price_paid (by decide) he hs hu ((directCap18_iff hs).mp (h.middle a ha))
  · intro x hx
    obtain ⟨a,ha,he,hu⟩ := ordinary_attained hx
    obtain ⟨e,w,hz,hs⟩ := paired_source18 ha
    exact price_paid (by decide) he hs hu ((directCap18_iff hs).mp (h.ordinary a e w hz))

end
end OddCoverVectors
#print axioms OddCoverVectors.later_bounds_count18
#print axioms OddCoverVectors.directCap18_iff
#print axioms OddCoverVectors.checks_of_later18
