import Gather26
import BorderProof26
import ZeroDomain26
namespace Gather26
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18
open OddCoverReplay24 OddCoverReplay25 OddCoverSymmetry25 Finset Local25
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option Elab.async false
attribute [local irreducible] vertical horizontal rep entriesSplit24x000 OddCoverBatch21.price

def Vertical : Prop := ∀ (x : Row) (b : Fin 2) (u : ℕ), u < 12 →
  ∃ T, Panel26.tableCheck u T = true ∧ Panel26.panel x b u T (vertical x.val b.val u) = true
def Horizontal : Prop := ∀ (j : ℕ), j ∈ reps → ∀ b : Fin 2,
  ∃ T, (∀ x : Bool, (List.range 12).all (Border26.tab T x) = true) ∧
    Border26.verify (decodeV16 j) b T (horizontal j b.val) = true

structure Readings : Prop where
  row : ∀ (x : Row) (b : Fin 2) (i : Fin 39), verifyRows x.val b.val i.val = true
  edge : ∀ j ∈ reps, ∀ (b : Fin 2) (i : Fin 39), verifyEdge j b.val i.val = true
  moved : ∀ (b : Fin 2) (i : Fin 39), verifyTransfer b.val i.val = true

theorem acc_eq (f : ℕ → ℕ) (n : ℕ) : acc f n = ∑ u ∈ range n, f u := by
  induction n with
  | zero => simp [acc]
  | succ n h => rw [acc, h,Finset.sum_range_succ]

theorem vertical_bound (h : Vertical) (p : Places) (b : Fin 2) (i : Fin 39) :
    let f := freeAt 0 (rate 0 (lane i) p) b
    rowSum f + insideSum f ≤ totalValue p.1.val b.val i.val := by
  have hv (u : ℕ) (hu : u < 12) :
      (∑ l ∈ range 8, freeAt 0 (rate 0 (lane i) p) b u (l+1)) ≤
        sectionValue p.1.val b.val i.val u := by
    obtain ⟨T,ht,hc⟩ := h p.1 b u hu
    rw [sectionValue,acc_eq]
    exact Panel26.paid ht hc i
  unfold totalValue
  rw [acc_eq]
  exact Nat.add_le_add (hv 0 (by decide))
    (Finset.sum_le_sum fun u hu => hv (u+1) (Nat.succ_lt_succ (mem_range.mp hu)))

theorem horizontal_bound (h : Horizontal) (r : Readings) (j : ℕ) (hj : j < 140)
    (b : Fin 2) (i : Fin 39) {u : ℕ} (hu : u < 12) :
    singleEdge 0 (decodeV16 j) i b u ≤ piece (atPos i.val b.val).amounts j u := by
  obtain ⟨hr,T,hm⟩ := orbit_sound j hj
  obtain ⟨M,ht,hp⟩ := h (rep j) hr b
  have he := r.edge _ hr b i
  simp only [verifyEdge,List.all_eq_true,decide_eq_true_eq] at he
  have htr := r.moved b i
  simp only [verifyTransfer,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at htr
  have hpay := (Border26.edge_ok ht hp i hu).trans (he u (List.mem_range.mpr hu))
  rw [← singleEdge_eq _ _ _ _ hu, T.transport_freeAt (T.relates_rate _ _) b hu
      (by decide : 0 < 9),hm]
  exact hpay.trans ((htr.2 j (List.mem_range.mpr hj)).2 u (List.mem_range.mpr hu)).le

theorem pieces (v : Vertical) (h : Horizontal) (r : Readings)
    (j : ℕ) (hj : j < 140) (b : Fin 2) (i : Fin 39) :
    SplitPieces (atPos i.val b.val) j b := by
  have htr := r.moved b i
  simp only [verifyTransfer,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at htr
  refine ⟨i,htr.1.2,?_⟩
  dsimp only
  rw [htr.1.1.1.1]
  refine ⟨fun _ hu => horizontal_bound h r j hj b i hu,?_⟩
  have hr := r.row (decodeV16 j).1 b i
  simp only [verifyRows,decide_eq_true_eq] at hr
  exact (vertical_bound v (decodeV16 j) b i).trans (hr.trans (htr.2 j (List.mem_range.mpr hj)).1.le)

def Closed : Prop :=
  ∀ t, required t 0 → ∀ j < 140, ∀ b : Fin 2,
    branchBill 0 (primary t 0 j) b ≤ allowance t 0 j

theorem closed (v : Vertical) (h : Horizontal) (r : Readings) : Closed := by
  intro t ht j hj b
  obtain ⟨flag,hf,_⟩ := ht
  obtain ⟨i,hi,hT⟩ := List.any_eq_true.mp (List.all_eq_true.mp Zero26.tariffs _ hf)
  simp only [Bool.and_eq_true,beq_iff_eq] at hT
  have ht' : (atPos i.val b.val).tag = t := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact hT.1
    · exact hT.2
  have htr := r.moved b i
  simp only [verifyTransfer,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at htr
  have hag := htr.1.1.1.1
  have hz : digit (atPos i.val b.val).aux j = 0 := by rw [htr.1.1.2];simp [digit]
  have hp := split_piece_bound (Zero26.valid i b) (pieces v h r j hj b i)
  have hn : ∀ k < 140, digit (atPos i.val b.val).aux k = 0 →
      bill (atPos i.val b.val).amounts k ≤
      allowance (atPos i.val b.val).tag (atPos i.val b.val).g k := (Zero26.valid i b).2
  have hEND := hp.trans (hn j hj hz)
  rwa [ht',hag] at hEND
end
end Gather26
#print axioms Gather26.closed
