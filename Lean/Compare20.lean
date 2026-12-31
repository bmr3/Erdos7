import Routes20
import ColCount20

/-! Exact count under both restrictions. Count once without the
additional symmetry to cross-check the earlier external enumeration. -/
namespace OddCoverBits20
open Finset OddCoverShape OddCoverGroups OddCoverRows18 OddCoverSlots OddCoverCols20
  OddCoverPacked OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
set_option Elab.async false
attribute [local irreducible] reps18 maps18 groups17 valid chosen

def length20 (g : ℕ) (y : VertY) :=
  if valid g then (chosen g (sideOf g) y).length else 28

lemma number (g : ℕ) (p : Places) : (retain20 g p).card = length20 g p.2 := by
  by_cases h : valid g = true
  · rw [retain20,length20,if_pos h,if_pos h]
    have hn : (chosen g (sideOf g) p.2).Nodup := by
      unfold chosen
      exact (show axis.Nodup by decide +kernel).filter _
    exact List.toFinset_card_of_nodup hn
  · rw [retain20,length20,if_neg h,if_neg h]
    simp [VertY,Col,OddCoverShape.Block]

def amount20 (m : ℕ → ℕ) (z : ℕ × ℕ) :=
  2 * leaderWeight19 z * OddCoverBits20.volume z.1 (sideOf z.1) (m z.1)

theorem amount_eq (zs : List (ℕ × ℕ)) (hv : (zs.all fun z => valid z.1) = true) :
    zs.map (OddCoverCols20.volume length20) = zs.map (amount20 yMask) := by
  apply List.map_congr_left
  intro z hz
  unfold OddCoverCols20.volume amount20
  have he : length20 z.1 = fun y => (chosen z.1 (sideOf z.1) y).length := by
    funext y
    rw [length20,if_pos (List.all_eq_true.mp hv z hz)]
  rw [he]
  exact congrArg (2 * leaderWeight19 z * ·)
    (count_window z.1 (sideOf z.1) (yMask z.1) (ys z.1) (codes_eq z.1))

attribute [local irreducible] amount20 plain19 retain20 length20 OddCoverCols20.volume

theorem amount_plain20 : (plain19.map (amount20 yMask)).sum = 2860 := by decide +kernel
theorem amount_maps20 : (maps18.map (amount20 yMask)).sum = 622102 := by decide +kernel

theorem count20 : OddCoverCols20.total retain20 = 16831074 := by
  rw [total_eq number,amount_eq plain19 plain_valid,amount_eq maps18 mapped_valid,amount_plain20,amount_maps20]

theorem exact20 : CostCaps17 rates16 ↔ OddCoverCols20.Tables retain20 :=
  OddCoverCols20.tables_iff good20

def uncompressed (f : ℕ → VertY → ℕ) (z : ℕ × ℕ) :=
  2 * leaderWeight19 z * (axis.map (f z.1)).sum

lemma full_eq (zs : List (ℕ × ℕ)) (hv : (zs.all fun z => valid z.1) = true) :
    zs.map (uncompressed length20) = zs.map (amount20 fun _ => all28) := by
  apply List.map_congr_left
  intro z hz
  unfold uncompressed amount20
  have he : length20 z.1 = fun y => (chosen z.1 (sideOf z.1) y).length := by
    funext y
    rw [length20,if_pos (List.all_eq_true.mp hv z hz)]
  rw [he]
  exact congrArg (2 * leaderWeight19 z * ·)
    (count_window z.1 (sideOf z.1) all28 axis (by decide +kernel))

private lemma tally (a : Row → ℕ) (b : VertY → ℕ) (l : List Row) :
    (l.map fun x => ∑ y : VertY, 2 * (a x * b y)).sum =
      2 * (l.map a).sum * (axis.map b).sum := by
  have ha : axis.toFinset = (univ : Finset VertY) := by
    exact eq_univ_of_forall fun y => List.mem_toFinset.mpr (in_axis y)
  rw [← List.sum_toFinset b (show axis.Nodup by decide +kernel),ha]
  simp only [← mul_sum]
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,
      Nat.mul_add 2, Nat.add_mul, Nat.mul_assoc 2 (a x)]

lemma old_one {T : ℕ → Places → Finset VertY} {f : ℕ → VertY → ℕ}
    (h : ∀ g p, (T g p).card = f g p.2) (g w : ℕ) (l : List Row) :
    (l.map fun x => ∑ y : VertY, (OddCoverRows19.trimmed w (x,y) (T g (x,y))).card).sum =
    2 * (l.map fun x => (kept w x).length).sum * (axis.map (f g)).sum := by
  refine Eq.trans ?_ (tally (fun x => (kept w x).length) (f g) l)
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  have hn : (kept w x).Nodup := (List.nodup_finRange 5).filter _
  exact sum_congr rfl fun y _ => by
    simp only [OddCoverRows19.trimmed,card_product,card_univ,Fintype.card_fin,
      List.toFinset_card_of_nodup hn,h]

theorem full_plain20 : (plain19.map (amount20 fun _ => all28)).sum = 5720 := by decide +kernel
theorem full_maps20 : (maps18.map (amount20 fun _ => all28)).sum = 717022 := by decide +kernel

private theorem full_total {T : ℕ → Places → Finset VertY} {f : ℕ → VertY → ℕ}
    (h : ∀ g p, (T g p).card = f g p.2) :
    OddCoverRows19.total T = 12 * (plain19.map (uncompressed f)).sum +
      27 * (maps18.map (uncompressed f)).sum := by
  unfold OddCoverRows19.total plans19
  simp_rw [old_one h]
  exact sum_plans19 fixed18 plain19 maps18 (fun l => (l.map (uncompressed f)).sum)
    profiles_card fixed18_count

attribute [local irreducible] uncompressed

theorem before_columns20 : OddCoverRows19.total retain20 = 19428234 := by
  rw [full_total number,full_eq plain19 plain_valid,full_eq maps18 mapped_valid,full_plain20,full_maps20]

end
end OddCoverBits20
#print axioms OddCoverBits20.count20
#print axioms OddCoverBits20.exact20
#print axioms OddCoverBits20.before_columns20
