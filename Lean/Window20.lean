import Toll20
import ColKinds20

/-! Count simultaneous retained choices, once over the full residual
domain and once over its symmetry representatives. The seven-bit table
is proved correct on its entire domain. -/
namespace OddCoverBits20
open Finset OddCoverShape
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def ones (m w : ℕ) := ((List.range m).filter w.testBit).length

lemma ones_add (i j w : ℕ) : ones (i+j) w = ones i w + ones j (w >>> i) := by
  simp only [ones,List.range_add,List.filter_append,List.length_append,List.filter_map,List.length_map]
  rw [show (w >>> i).testBit = (fun a => w.testBit (i + a)) from funext fun _ => Nat.testBit_shiftRight _]; rfl

def small (i : ℕ) := (0xfb5d6cd6cb23d6cb23b238dad6cb23b238dab238da8da691d6cb23b238dab238da8da691b238da8da6918da691691448 >>> (3*i)) &&& 7

theorem seven (w : ℕ) : ones 7 w = small (w % 128) := by
  have ht : ∀ i : Fin 128, ones 7 i.val = small i.val := by decide +kernel
  refine (Eq.trans ?_ (ht ⟨w%128,Nat.mod_lt _ (by decide)⟩))
  unfold ones
  congr 1
  apply List.filter_congr
  intro i hi
  change _ = (w % 2^7).testBit i
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (List.mem_range.mp hi),Bool.true_and]

def pop (w : ℕ) :=
  small (w%128) + (small ((w >>> 7)%128) +
    (small ((w >>> 14)%128) + small ((w >>> 21)%128)))

theorem pop_eq (w : ℕ) : ones 28 w = pop w := by
  rw [show 28=7+(7+(7+7)) by decide,ones_add,ones_add 7 (7+7),ones_add 7 7]
  simp only [seven,← Nat.shiftRight_add]
  rfl

def chosen (g : ℕ) (b : Fin 2) (y : VertY) :=
  axis.filter fun s => ((book b).keep s).testBit (offset g + code y)

def volume (g : ℕ) (b : Fin 2) (m : ℕ) :=
  (axis.map fun s => pop (((book b).keep s >>> offset g) &&& m)).sum

lemma transpose (l k : List VertY) (p : VertY → VertY → Bool) :
    (l.map fun y => (k.filter (p y)).length).sum =
      (k.map fun s => (l.filter fun y => p y s).length).sum := by
  induction k with
  | nil => simp
  | cons s k ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    have add : (l.map fun y => (if p y s then 1 else 0 : ℕ)).sum =
        (l.filter fun y => p y s).length := by
      clear ih
      induction l with
      | nil => simp
      | cons y l h =>
        rw [List.map_cons,List.sum_cons,List.filter_cons]
        by_cases e : p y s = true <;> simp [e, h, Nat.add_comm]
    rw [← add,← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro y _
    by_cases e : p y s = true <;> simp [e,Nat.add_comm]

lemma count_window (g : ℕ) (b : Fin 2) (m : ℕ) (l : List VertY)
    (hl : l.map code = (List.range 28).filter m.testBit) :
    (l.map fun y => (chosen g b y).length).sum = volume g b m := by
  unfold chosen volume
  rw [transpose]
  congr 1
  apply List.map_congr_left
  intro s _
  let w := (book b).keep s >>> offset g
  have he : (((l.map code).filter w.testBit).length) =
      (l.filter fun y => ((book b).keep s).testBit (offset g + code y)).length := by
    simp only [List.filter_map,List.length_map,Function.comp_def,w,Nat.testBit_shiftRight]
  rw [← he,hl,List.filter_filter,← pop_eq,ones]
  congr 1
  apply List.filter_congr
  intro i _
  simp only [Nat.testBit_and,w,Nat.testBit_shiftRight]

end OddCoverBits20
#print axioms OddCoverBits20.count_window
