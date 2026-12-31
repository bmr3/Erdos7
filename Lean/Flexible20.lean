import JoinBlend17
import CashA20
import CashB20
import CashC20
import CashD20

/-! Direct reuse of the original streams. The common threshold is
checked against enlarged upper budgets for all residual vertices. -/
namespace OddCoverPacked
open OddCoverSummary
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def Blended20 (xs : List ℕ) := ∀ x ∈ xs, testWord20 x = true

lemma blended20_digits (m z : ℕ) (h : scanPacked20 m z = true) :
    Blended20 (digits 0 m z) := by
  induction m generalizing z with
  | zero => simp [Blended20,digits]
  | succ n ih =>
    rw [scanPacked20,Bool.and_eq_true] at h
    intro x hx
    rw [digits,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact h.1
    · exact ih _ h.2 x hx

lemma blended20_append {xs ys : List ℕ} (hx : Blended20 xs) (hy : Blended20 ys) : Blended20 (xs++ys) := by
  intro x h
  exact (List.mem_append.mp h).elim (hx x) (hy x)

lemma blended20_rows (xs : List OddCoverSummary.Block) (h : OddCoverPacked.verify20 xs = true) :
    Blended20 (rows 0 xs) := by
  induction xs with
  | nil => simp [Blended20,rows]
  | cons q xs ih =>
    obtain ⟨m,z⟩ := q
    rw [OddCoverPacked.verify20,Bool.and_eq_true] at h
    rw [rows]
    exact blended20_append (blended20_digits m z h.1) (ih h.2)

theorem all_blended20 : Blended20 coarseRows :=
  (blended20_append (blended20_append (blended20_append (blended20_append (blended20_append (blended20_rows coarse0 loose20_checked0)
    (blended20_rows coarse1 loose20_checked1))
    (blended20_append (blended20_rows coarse2 loose20_checked2)
    (blended20_append (blended20_rows coarse3 loose20_checked3)
    (blended20_rows coarse4 loose20_checked4))))
    (blended20_append (blended20_append (blended20_rows coarse5 loose20_checked5)
    (blended20_rows coarse6 loose20_checked6))
    (blended20_append (blended20_rows coarse7 loose20_checked7)
    (blended20_append (blended20_rows coarse8 loose20_checked8)
    (blended20_rows coarse9 loose20_checked9)))))
    (blended20_append (blended20_append (blended20_append (blended20_rows coarse10 loose20_checked10)
    (blended20_rows coarse11 loose20_checked11))
    (blended20_append (blended20_rows coarse12 loose20_checked12)
    (blended20_append (blended20_rows coarse13 loose20_checked13)
    (blended20_rows coarse14 loose20_checked14))))
    (blended20_append (blended20_append (blended20_rows coarse15 loose20_checked15)
    (blended20_rows coarse16 loose20_checked16))
    (blended20_append (blended20_rows coarse17 loose20_checked17)
    (blended20_append (blended20_rows coarse18 loose20_checked18)
    (blended20_rows coarse19 loose20_checked19))))))
    (blended20_append (blended20_append (blended20_append (blended20_append (blended20_rows coarse20 loose20_checked20)
    (blended20_rows coarse21 loose20_checked21))
    (blended20_append (blended20_rows coarse22 loose20_checked22)
    (blended20_append (blended20_rows coarse23 loose20_checked23)
    (blended20_rows coarse24 loose20_checked24))))
    (blended20_append (blended20_append (blended20_rows coarse25 loose20_checked25)
    (blended20_rows coarse26 loose20_checked26))
    (blended20_append (blended20_rows coarse27 loose20_checked27)
    (blended20_append (blended20_rows coarse28 loose20_checked28)
    (blended20_rows coarse29 loose20_checked29)))))
    (blended20_append (blended20_append (blended20_append (blended20_rows coarse30 loose20_checked30)
    (blended20_rows coarse31 loose20_checked31))
    (blended20_append (blended20_rows coarse32 loose20_checked32)
    (blended20_append (blended20_rows coarse33 loose20_checked33)
    (blended20_rows coarse34 loose20_checked34))))
    (blended20_append (blended20_append (blended20_rows coarse35 loose20_checked35)
    (blended20_append (blended20_rows coarse36 loose20_checked36)
    (blended20_rows coarse37 loose20_checked37)))
    (blended20_append (blended20_rows coarse38 loose20_checked38)
    (blended20_append (blended20_rows coarse39 loose20_checked39)
    (blended20_rows coarse40 loose20_checked40)))))))

theorem residual_bound20 (x : ℕ) (hx : x ∈ coarseRows)
    (r c b : ℕ) (hr : r < 5) (hc : c < 4) (hb : b < 7) :
    120000 * blendValue ((idx x).2.2/28%5) ((idx x).2.2/7%4) ((idx x).2.2%7)
      r c b (looseWord20 (tableKey x)) ≤
    999999980 * blendValue ((idx x).2.2/28%5) ((idx x).2.2/7%4) ((idx x).2.2%7)
      r c b (fuelWord (idx x).1) := by
  have h : check (looseWord20 (tableKey x)) (fuelWord (idx x).1) (999999980) (idx x).2.2 = true :=
    all_blended20 x hx
  exact checked_bound h r c b hr hc hb

end OddCoverPacked
#print axioms OddCoverPacked.all_blended20
#print axioms OddCoverPacked.residual_bound20

namespace OddCoverPacked
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverInteger OddCoverCoarse OddCoverSummary
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
attribute [local irreducible] coarseRows groups17 looseWord20 fuelWord

def looseCost20 (g : ℕ) (p : Places) := slot (looseWord20 g) (index p)

theorem blends20 (x : ℕ) (hx : x ∈ coarseRows) (t : Places) :
    120000 * fastBlend (decodeV16 (idx x).2.2) t (looseCost20 (tableKey x)) ≤
      999999980 * fastBlend (decodeV16 (idx x).2.2) t (reserveN (frame16 (idx x).1)) := by
  have he : reserveN (frame16 (idx x).1) =
      fun p => slot (fuelWord (idx x).1) (index p) := funext fun p => (reserves17 _ p).symm
  unfold looseCost20
  rw [he,fast_word,fast_word]
  exact residual_bound20 _ hx _ _ _ t.1.isLt t.2.1.isLt t.2.2.isLt

def Flexible20 (T : TableRates) :=
  ∀ g ∈ groups17, ∀ t : Places, baseTable T (g/560) (g/2%280) (g%2) t ≤ looseCost20 g t

theorem coarse_of_flexible {T : TableRates} (ha : ∀ r, Accuracy r (T r))
    (h : Flexible20 T) : Regime16 OddCoverShape.coarse16 := by
  intro k hk
  rw [← coarse_keys] at hk
  obtain ⟨x,hx,rfl⟩ := address_mem.mp hk
  obtain ⟨hs,hj,hb⟩ := tableKey_eq x
  have hc := h _ (groups_complete _ hx)
  rw [hs,hj,hb] at hc
  apply initial_key (u:=999999980) _ (by decide)
  apply initial_sound ha _ _ _ (OddCoverSummary.discount x)
  intro t
  exact (Nat.mul_le_mul_left _ (fast_mono _ t hc)).trans (blends20 _ hx t)

end
end OddCoverPacked
#print axioms OddCoverPacked.blends20
#print axioms OddCoverPacked.coarse_of_flexible
