import Across26
import Room26

namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 250000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price frame16 patterns OddCoverSum21.select

def Due (e : Entry) (q : Quad) :=
  piece e.amounts (quadIndex q) 0 + secondPart e q ≤ room e

theorem payable {e : Entry} (h : CornerBound e) (q : Quad) (hd : Due e q) :
    markedBill e.g (primary e.tag e.g e.key) q ≤ room e := by
  let f := commonAt e.g (primary e.tag e.g e.key) q
  have he : overLayers f = f 0 0 + rowSum f + columnSum (fun u => f u 0) + insideSum f :=
    decomposition f (fun u => f u 0) (fun _ _ => rfl)
  change overLayers f ≤ _
  rw [he,Nat.add_assoc (f 0 0) (rowSum f),Nat.add_assoc (f 0 0)]
  exact (Nat.add_le_add (h q) (Nat.le_refl _)).trans hd

theorem discount {I : TableOfEntries} (hs : Splits I) {e : Entry}
    (he : Valid true e) {r : Route26} (hc : validRoute26 I e r = true)
    (q : Quad) (h : ¬ active26 r q) : Due e q := by
  have hx : r.2.1 ≠ 140 := fun heq => h (Or.inl heq)
  have hbad : quadIndex q ∉ r.2.2.2 := fun hb => h (Or.inr hb)
  unfold validRoute26 at hc
  rw [if_neg (by simpa using hx)] at hc
  cases h0 : pick I r.1 with
  | none => simp only [h0,Bool.false_eq_true] at hc
  | some a =>
    cases h1 : pick I (r.1+1) with
    | none => simp only [h0,h1,Bool.false_eq_true] at hc
    | some d =>
      rw [h0,h1] at hc
      simp only [usable,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨ux,uy⟩,tx⟩,ty⟩,ha⟩,hd⟩,hop⟩ := hc
      have haux : e.aux < 140 := he.2.1
      apply le_trans _ (over_sound haux hop q hbad)
      refine Nat.add_le_add (Nat.le_refl _) ?_
      split
      · next hb => exact reduce_source hs h0 ux uy tx ty ha q hb
      · next hb => exact reduce_source hs h1 ux uy tx ty hd q (by omega)

def AllGood (I : TableOfEntries) : TableOfEntries → List (List Route26) → Prop
  | [], [] => True
  | xs::ys, rs::ss => good I xs rs = true ∧ AllGood I ys ss
  | _, _ => False

theorem by_paid {I C : TableOfEntries} (hex : Exhaustive I)
    (hi : Certified I false) (hs : Splits I)
    (hl : ∀ xs ∈ I, GeometricBlock C xs)
    (hp : ∀ ys ∈ C, ∀ e ∈ ys, ∀ q : Quad,
      markedBill e.g (primary e.tag e.g e.key) q ≤ room e) :
    InitialBills := by
  intro t g ht j hj
  apply Finset.sup_le
  intro q _
  obtain ⟨xs,hx,e,he,eq⟩ := hex t g ht q.1.val q.1.isLt
  simp only [stamp,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,hb⟩ := eq
  by_cases hz : digit e.aux j = 0
  · exact (marked_le_branch _ _ q).trans
      ((split_piece_bound (hi xs hx e he) (hs xs hx e he j hj hz q.1 hb)).trans
        ((hi xs hx e he).2 j hj hz))
  obtain ⟨ys,hy,y,hy',ht',hg,hc,T,htarget⟩ := hl xs hx e he j hz
  have hm : common e.g (curve e.tag) (decodeV16 j) =
      common y.g (curve e.tag) (decodeV16 y.key) := by
    rw [T.common_eq (curve e.tag),htarget,hg]
  apply le_trans (Finset.le_sup (f := markedBill e.g (primary e.tag e.g j)) (Finset.mem_univ q))
  rw [show univ.sup (markedBill e.g (primary e.tag e.g j)) =
    common y.g (curve e.tag) (decodeV16 y.key) from hm]
  apply Finset.sup_le
  intro u _
  have hh := hp ys hy y hy' u
  rw [← ht'] at hh
  exact hh.trans hc

end
end CommonCorner26
#print axioms CommonCorner26.discount
#print axioms CommonCorner26.by_paid
