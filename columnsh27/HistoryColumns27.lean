import HistoryRead27

/-! Compare the historical vertical caches against the twelfth-index word.
Only the horizontal layers are recomputed, from the independent estimates. -/
namespace History27
open Finset OddCoverShape OddCoverGroups OddCoverSlots OddCoverCoarse OddCoverInteger
open OddCoverSummary OddCoverPacked OddCoverRows18 OddCoverClosure20 OddCoverClosure23
open OddCoverReplay24 OddCoverReplay25 OddCoverBridge26 OddCoverSymmetry25
open OddCoverFree21 OddCoverIntegration27 OddCoverAxes OddCoverCols20
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 60000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price selected20 OddCoverSum21.select frame16
  OddCoverBits20.retain20 OddCoverBatch21.rowResult OddCoverBatch21.result targets

theorem cache_bound {e : Entry} (h : verified e = true) (p : Places) :
    subtotal e.g e.key (normalize e.g p).1.val (plane e.tag) ≤
      piece e.amounts (address p) 12 := by
  let y := leader19 e.g p.1
  simp only [verified,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      decide_eq_true_eq] at h
  have hy := h y (List.mem_finRange y) p.1 (List.mem_finRange p.1)
  have hh := hy.resolve_left (by rw [show twins19 e.g p.1 y = true from leader_spec19 ..];decide)
  have ht := hh (7*p.2.1.val+p.2.2.val) (List.mem_range.mpr (by omega))
  rw [← Nat.add_assoc] at ht
  exact ht

theorem prices : Charges originalTable :=
  fun r g p =>
    agree_packed g (originalTable r g p) p (slotIndex r) (OddCoverRows18.curve r)
      (scaled_eq g r p) (lane_eq r)

lemma restricted_horizontal (r : Profile15) (g w : ℕ) (b : Fin 2) (q : Places)
    (u : ℕ) (hu : u < 12) :
    reachLayer r g w b u 0 q ≤ freeAt g (rate g (lane (slotIndex r)) q) b u 0 := by
  let K := (kept w q.1).toFinset ×ˢ keepY g (0 != (0 : ℕ)) q.2
  change up (K.sup (candidate (frame16 (g/560)) (originalTable r g q u 0) b u 0)) _ ≤ _
  unfold up freeAt
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  refine Finset.sup_le fun s _ => ?_
  rw [(prices r g q).candidate_eq hu (by decide)]
  exact Finset.le_sup (mem_univ s)

lemma rotated_horizontal (r : Profile15) (g w : ℕ) (b : Fin 2) (p q : Places)
    (u : ℕ) (hu : u < 12) (hx : u < 1 → q.1 = (normalize g p).1)
    (hy : q.2 = (normalize g p).2) :
    reachLayer r g w b u 0 q ≤ freeAt g (rate g (lane (slotIndex r)) p) b u 0 := by
  obtain ⟨T,hT⟩ := normalize_action g p
  rw [T.transport_freeAt (T.relates_rate _ _) b hu (by decide),hT]
  apply le_trans (restricted_horizontal r g w b q u hu)
  unfold freeAt
  rw [layer_invariant g _ q (normalize g p) u 0 hx (fun _ => hy)]

lemma cost_le (r : Profile15) (g w : ℕ) (b : Fin 2) (p : Places) :
    let f := freeAt g (rate g (lane (slotIndex r)) p) b
    OddCoverBatch21.lastColumn r g w b (normalize g p) ≤
      f 0 0 + columnSum (fun u => f u 0) + subtotal g b.val (normalize g p).1.val
        (OddCoverBatch21.tag r) := by
  let f := freeAt g (rate g (lane (slotIndex r)) p) b
  let s := cut 1 11 8 (reachLayer r g w b)
  have h0 : s.corners (normalize g p) ≤ f 0 0 := by
    simp only [s,cut,sumN,Nat.zero_add]
    exact rotated_horizontal r g w b p _ 0 (by decide) (fun _ => rfl) rfl
  have h1 : s.cols (normalize g p).2 ≤ columnSum (fun u => f u 0) := by
    simp only [s,cut,sumN_eq,columnSum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Nat.add_comm 1]
    exact rotated_horizontal r g w b p _ _ (Nat.succ_lt_succ (mem_range.mp hu))
      (fun h => by omega) rfl
  let X := OddCoverBatch21.slot (OddCoverBatch21.rowResult g b.val (normalize g p).1.val)
    (OddCoverBatch21.tag r)
  let Y := OddCoverBatch21.slot (OddCoverBatch21.result g b.val) (OddCoverBatch21.tag r)
  change s.corners (normalize g p) + X + (s.cols (normalize g p).2 + Y) ≤
      f 0 0 + columnSum (fun u => f u 0) + (X+Y)
  exact (Nat.add_le_add (Nat.add_le_add h0 (Nat.le_refl X))
    (Nat.add_le_add h1 (Nat.le_refl Y))).trans (by omega)

theorem from_entry {r : Profile15} {g w : ℕ} (hw : (g,w) ∈ plans19 r)
    (H : CommonCorner26.Splits IndependentData)
    (p : Places) (hn : (r,g,normalize g p) ∉ selected20) (b : Fin 2) :
    OddCoverBatch21.lastColumn r g w b (normalize g p) ≤ ledger r g p := by
  obtain ⟨xs,hx,e,he,eq⟩ := allPlans (code r) g (on_plan hw) b.val b.isLt
  simp only [stamp,Prod.mk.injEq] at eq
  obtain ⟨ht,hg,hb⟩ := eq
  have hz : digit e.aux (address p) = 0 := by
    by_contra hne
    have h := allSelected xs hx e he _ hne r ht.symm
    rw [normal,hg,decode_address] at h
    exact hn h
  have h1 := CommonCorner26.getY (H xs hx e he (address p) (address_lt p) hz b hb)
  rw [ht,hg,primary,source,decode_address] at h1
  have h2 := cache_bound (List.all_eq_true.mp (List.all_eq_true.mp every xs hx) e he) p
  rw [hg,hb,ht,plane_eq] at h2
  have hp := (allIndependent xs hx e he).2 _ (address_lt p) hz
  rw [ht,hg] at hp
  rw [ledger_eq]
  apply (cost_le r g w b p).trans
  apply le_trans _ hp
  exact single_le_bill e.amounts _ (allIndependent xs hx e he).1 (fun u => freeAt g (rate g (lane (slotIndex r)) p) b u 0) _ h1 h2

theorem columns_of_split (H : CommonCorner26.Splits IndependentData) :
    OddCoverBatch21.Columns OddCoverSum21.budget := by
  rintro r ⟨g,w⟩ hw x hx y hy hn b
  unfold OddCoverSum21.budget
  apply Finset.le_inf'
  intro p _
  split
  · next he =>
    have h := from_entry hw H p (by rwa [he]) b
    rw [he] at h
    exact h
  · have h := from_entry hw H (x,y) (by rwa [normalize_fixed hx hy]) b
    rw [normalize_fixed hx hy] at h
    exact h

end
end History27
#print axioms History27.cost_le
#print axioms History27.columns_of_split

