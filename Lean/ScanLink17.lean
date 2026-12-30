import SummaryTests16
import BlendA17
import BlendB17
import BlendC17
import BlendD17
import Conservation17

/-! The checked input words are definitionally equal to the blocks used
by the direct-key partition. Every blend is tested against its own ceiling. -/
namespace OddCoverPacked
open OddCoverSummary
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def Blended (xs : List ℕ) := ∀ x ∈ xs, testWord x = true

lemma blended_digits (m z : ℕ) (h : scanPacked m z = true) :
    Blended (digits 0 m z) := by
  induction m generalizing z with
  | zero => simp [Blended,digits]
  | succ n ih =>
    rw [scanPacked,Bool.and_eq_true] at h
    intro x hx
    rw [digits,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact h.1
    · exact ih _ h.2 x hx

lemma blended_append {xs ys : List ℕ} (hx : Blended xs) (hy : Blended ys) : Blended (xs++ys) := by
  intro x h
  exact (List.mem_append.mp h).elim (hx x) (hy x)

lemma blended_rows (xs : List OddCoverSummary.Block) (h : OddCoverPacked.verify xs = true) :
    Blended (rows 0 xs) := by
  induction xs with
  | nil => simp [Blended,rows]
  | cons q xs ih =>
    obtain ⟨m,z⟩ := q
    rw [OddCoverPacked.verify,Bool.and_eq_true] at h
    rw [rows]
    exact blended_append (blended_digits m z h.1) (ih h.2)

theorem all_blended : Blended coarseRows :=
  (blended_append (blended_append (blended_append (blended_append (blended_append (blended_rows coarse0 checked0)
    (blended_rows coarse1 checked1))
    (blended_append (blended_rows coarse2 checked2)
    (blended_append (blended_rows coarse3 checked3)
    (blended_rows coarse4 checked4))))
    (blended_append (blended_append (blended_rows coarse5 checked5)
    (blended_rows coarse6 checked6))
    (blended_append (blended_rows coarse7 checked7)
    (blended_append (blended_rows coarse8 checked8)
    (blended_rows coarse9 checked9)))))
    (blended_append (blended_append (blended_append (blended_rows coarse10 checked10)
    (blended_rows coarse11 checked11))
    (blended_append (blended_rows coarse12 checked12)
    (blended_append (blended_rows coarse13 checked13)
    (blended_rows coarse14 checked14))))
    (blended_append (blended_append (blended_rows coarse15 checked15)
    (blended_rows coarse16 checked16))
    (blended_append (blended_rows coarse17 checked17)
    (blended_append (blended_rows coarse18 checked18)
    (blended_rows coarse19 checked19))))))
    (blended_append (blended_append (blended_append (blended_append (blended_rows coarse20 checked20)
    (blended_rows coarse21 checked21))
    (blended_append (blended_rows coarse22 checked22)
    (blended_append (blended_rows coarse23 checked23)
    (blended_rows coarse24 checked24))))
    (blended_append (blended_append (blended_rows coarse25 checked25)
    (blended_rows coarse26 checked26))
    (blended_append (blended_rows coarse27 checked27)
    (blended_append (blended_rows coarse28 checked28)
    (blended_rows coarse29 checked29)))))
    (blended_append (blended_append (blended_append (blended_rows coarse30 checked30)
    (blended_rows coarse31 checked31))
    (blended_append (blended_rows coarse32 checked32)
    (blended_append (blended_rows coarse33 checked33)
    (blended_rows coarse34 checked34))))
    (blended_append (blended_append (blended_rows coarse35 checked35)
    (blended_append (blended_rows coarse36 checked36)
    (blended_rows coarse37 checked37)))
    (blended_append (blended_rows coarse38 checked38)
    (blended_append (blended_rows coarse39 checked39)
    (blended_rows coarse40 checked40)))))))

def tableKey (x : ℕ) := code x / 140 * 2 + discount x

theorem residual_bound (x : ℕ) (hx : x ∈ coarseRows)
    (r c b : ℕ) (hr : r < 5) (hc : c < 4) (hb : b < 7) :
    120000 * blendValue ((idx x).2.2/28%5) ((idx x).2.2/7%4) ((idx x).2.2%7)
      r c b (costWord (tableKey x)) ≤
    ceiling x * blendValue ((idx x).2.2/28%5) ((idx x).2.2/7%4) ((idx x).2.2%7)
      r c b (fuelWord (idx x).1) := by
  have h : check (costWord (tableKey x)) (fuelWord (idx x).1) (ceiling x) (idx x).2.2 = true :=
    all_blended x hx
  exact checked_bound h r c b hr hc hb

end OddCoverPacked
#print axioms OddCoverPacked.all_blended
#print axioms OddCoverPacked.residual_bound
