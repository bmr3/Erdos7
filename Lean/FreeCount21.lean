import Free21

/-! Cost of materializing the four slices of every separate table,
including those entries that could be skipped by the common branch.
Each cell counts every candidate, including the two branch choices. -/
namespace OddCoverFree21
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverSlots OddCoverPacked
  OddCoverInteger OddCoverRows18 OddCoverRows19 OddCoverAxes OddCoverBits20 OddCoverCols20
open scoped Classical
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 26000
set_option Elab.async false
attribute [local irreducible] reps18 maps18 groups17 valid chosen picked targets plain19

def widthY (g : ℕ) (m : ℕ) :=
  (axis.map fun s => pop ((targets (sideOf g) false s >>> offset g) &&& m)).sum

lemma count_y (g : ℕ) (m : ℕ) (l : List VertY)
    (hl : l.map code = (List.range 28).filter m.testBit) :
    (l.map fun y => (picked g false y).length).sum = widthY g m := by
  unfold picked widthY
  rw [OddCoverBits20.transpose]
  congr 1
  apply List.map_congr_left
  intro s _
  let w := targets (sideOf g) false s >>> offset g
  have he : (((l.map code).filter w.testBit).length) =
      (l.filter fun y => (targets (sideOf g) false s).testBit (offset g + code y)).length := by
    simp only [List.filter_map,List.length_map,Function.comp_def,w,Nat.testBit_shiftRight]
  rw [← he,hl,List.filter_filter,← pop_eq,ones]
  congr 1
  apply List.filter_congr
  intro i _
  simp only [Nat.testBit_and,w,Nat.testBit_shiftRight]

lemma number21 (g : ℕ) (f : Bool) (y : VertY) (h : valid g = true) :
    (keepY g f y).card = (picked g f y).length := by
  rw [keepY,if_pos h]
  apply List.toFinset_card_of_nodup
  unfold picked
  exact (show axis.Nodup by decide +kernel).filter _

abbrev Rule21 := ℕ → Bool → VertY → Finset VertY

def old : Rule21 := fun g _ y => retain20 g (0,y)

def band (T : Rule21) (g w : ℕ) (x : Row) :=
  ((ys g).map fun y => (trimmed w (x,y) (T g false y)).card).sum +
    8 * (trimmed w (x,(0,0)) (T g true (0,0))).card

def cache (T : Rule21) (z : ℕ × ℕ) :=
  ((leaders19 z.1).map (band T z.1 z.2)).sum + 11 * band T z.1 z.2 0

def tally21 (T : Rule21) := ∑ r : Profile15, ((plans19 r).map (cache T)).sum

def vertical (T : Rule21) (g : ℕ) :=
  ((ys g).map fun y => (T g false y).card).sum + 8 * (T g true (0,0)).card

private lemma band_eq (T : Rule21) (g w : ℕ) (x : Row) :
    band T g w x = 2 * (kept w x).length * vertical T g := by
  have hn : (kept w x).Nodup := (List.nodup_finRange 5).filter _
  unfold band vertical
  simp only [trimmed,card_product,card_univ,Fintype.card_fin,List.toFinset_card_of_nodup hn]
  rw [Nat.mul_add]
  apply congrArg₂ (· + ·)
  · induction ys g with
    | nil => simp
    | cons y l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Nat.mul_add]
      simp only [Nat.mul_assoc]
  · ring

def reduced (v : ℕ → ℕ) (z : ℕ × ℕ) :=
  2 * (leaderWeight19 z + 11 * (kept z.2 0).length) * v z.1

lemma cache_eq (T : Rule21) : cache T = reduced (vertical T) := by
  funext z
  unfold cache reduced leaderWeight19
  rw [band_eq,Nat.mul_add,Nat.add_mul]
  apply congrArg₂ (· + ·)
  · induction leaders19 z.1 with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,band_eq,Nat.mul_add,Nat.add_mul]
  · ring

def before (g : ℕ) :=
  OddCoverBits20.volume g (sideOf g) (yMask g) + 8 * (chosen g (sideOf g) (0,0)).length

def after (g : ℕ) := widthY g (yMask g) + 8 * (picked g true (0,0)).length

lemma before_eq (g : ℕ) (h : valid g = true) : vertical old g = before g := by
  unfold vertical old before
  simp only [number,length20,h,if_true]
  rw [count_window g (sideOf g) (yMask g) (ys g) (codes_eq g)]

lemma after_eq (g : ℕ) (h : valid g = true) : vertical keepY g = after g := by
  unfold vertical after
  simp only [number21 g _ _ h]
  rw [count_y g (yMask g) (ys g) (codes_eq g)]

lemma tally_eq {T : Rule21} {v : ℕ → ℕ} (e : ∀ g, valid g = true → vertical T g = v g) :
    tally21 T = 12 * (plain19.map (reduced v)).sum + 27 * (maps18.map (reduced v)).sum := by
  have aux (zs : List (ℕ × ℕ)) (hv : (zs.all fun z => valid z.1) = true) :
      zs.map (cache T) = zs.map (reduced v) := by
    rw [cache_eq]
    apply List.map_congr_left
    intro z hz
    unfold reduced
    rw [e _ (List.all_eq_true.mp hv z hz)]
  unfold tally21 plans19
  rw [sum_plans19 fixed18 plain19 maps18 (fun l => (l.map (cache T)).sum)
    profiles_card fixed18_count, aux plain19 plain_valid, aux maps18 mapped_valid]

attribute [local irreducible] before after reduced

theorem old_plain : (plain19.map (reduced before)).sum = 18012 := by decide +kernel
theorem new_plain : (plain19.map (reduced after)).sum = 16986 := by decide +kernel
theorem old_maps : (maps18.map (reduced before)).sum = 2819002 := by decide +kernel
theorem new_maps : (maps18.map (reduced after)).sum = 1904508 := by decide +kernel

theorem old_count : tally21 old = 76329198 := by
  rw [tally_eq before_eq,old_plain,old_maps]
theorem new_count : tally21 keepY = 51625548 := by
  rw [tally_eq after_eq,new_plain,new_maps]
theorem savings : tally21 keepY + 24703650 = tally21 old := by
  rw [new_count,old_count]

end
end OddCoverFree21
#print axioms OddCoverFree21.savings
