import LocalLink25
namespace Local25
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18
open OddCoverBatch21 OddCoverSymmetry25 OddCoverReplay24 OddCoverReplay25
open Finset
noncomputable section
set_option maxHeartbeats 100000000
set_option maxRecDepth 40000
set_option Elab.async false
attribute [local irreducible] price entriesSplit24x000

def orbit : List ℕ := [0,1,2,28,29,30]
def moveCode : ℕ → ℕ
 | 1  => 0x64532013120432106453201312043210
 | 2  => 0x54631022130432104653021132043210
 | 28 => 0x65432103210432016543210321043201
 | 29 => 0x64532013120432016453201312043201
 | 30 => 0x54631022130432014653021132043201
 | _  => 0

theorem moveOK : orbit.all (fun j => passes 0 j 0 (moveCode j)) = true :=
  by decide +kernel

def part (e : Entry) (u j : ℕ) := digit (clean ((e.amounts[u]?).getD 0)) j

def matchesAt (b : ℕ) := (List.range 39).all fun i =>
  let e := atPos i b
  orbit.all fun j => digit e.aux j == 0 &&
    (List.range 12).all fun u => amountAt e u == part e u j

theorem matchesOK : ∀ b : Fin 2, matchesAt b.val = true := by decide +kernel

def Family : Prop := ∀ b : Fin 2, ∀ u < 12, PaidAt b u

theorem paid_orbit (w : Family) (b : Fin 2) (i : Fin 39) (j : ℕ) (hj : j ∈ orbit) :
    let e := atPos i.val b.val
    digit e.aux j = 0 ∧
    ∀ u < 12, freeAt e.g (primary e.tag e.g j) b u 0 ≤ part e u j := by
  obtain ⟨T,hm⟩ := passes_sound (List.all_eq_true.mp moveOK j hj)
  have hx := matchesOK b
  simp only [matchesAt,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at hx
  have hn := hx i.val (List.mem_range.mpr i.isLt) j hj
  refine ⟨hn.1,?_⟩
  intro u hu
  obtain ⟨hg,_,_,_,hp⟩ := w b u hu i
  rw [← hn.2 u (List.mem_range.mpr hu)]
  rw [hg, primary]
  rw [T.transport_freeAt (T.relates_rate _ _) b hu (by decide : 0 < 9),hm]
  rw [hg,primary] at hp
  exact hp

theorem joint_orbit (w : Family) (q : Quad) (i : Fin 39) (j : ℕ) (hj : j ∈ orbit) :
    let e := atPos i.val q.1.val
    (∑ u ∈ range 12, commonAt e.g (primary e.tag e.g j) q u 0) ≤
      ∑ u ∈ range 12, part e u j := by
  apply Finset.sum_le_sum
  intro u hu
  exact (marked_le_freeAt _ _ q u 0).trans ((paid_orbit w q.1 i j hj).2 u (mem_range.mp hu))
end
end Local25
#print axioms Local25.paid_orbit
#print axioms Local25.joint_orbit
