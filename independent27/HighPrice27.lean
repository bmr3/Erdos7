import HighCheck27
import MarkDue27
namespace High27
open OddCoverShape OddCoverGroups OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26
open OddCoverInteger OddCoverSymmetry25 Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] frame16 first OddCoverTail26.index
abbrev F := frame16 (1120/560)
abbrev P (e : Entry) (i u v : ℕ) := (site e i).highT u v
lemma price_eq {e : Entry} (_he : e.shape = 2) (i : ℕ) (z : Grid)
    (u v n : ℕ) (hn : n < 141) :
    price (make e i z) u v n = P e i u v z n := by
  have hg : FastMark27.get ((make e i z).pr) n = first true e z n := by
    dsimp only [make,FastMark27.get]
    rw [dif_pos (by simpa using hn),List.getElem_toArray,List.getElem_map,List.getElem_range]
  unfold price
  rw [hg]
  rcases u with _|_|u <;> cases v <;> rfl

lemma base_eq {e : Entry} (he : e.shape = 2) (i : ℕ) (q : Quad)
    (u v : ℕ) (s : Places) (z : Grid) :
    load q s u v (make e i z) = base F q.1 u v s z := by
  dsimp only [load,make,base]
  rw [he]

lemma rest_eq {e : Entry} (he : e.shape = 2) (i : ℕ) (q : Quad)
    (u v : ℕ) (s : Places) (z : Grid) :
    rest q s u v (make e i z) = restLoad F q u v s z := by
  dsimp only [rest,make,restLoad,Quad.score]
  rw [he]

lemma run_bound (f : C → ℕ) (u v d : ℕ) (xs : List C) (a b : ℕ) :
    a + (xs.map fun z => price z u v (f z)).sum = (run f u v d xs a b).1 ∧
    b ≤ (run f u v d xs a b).2 ∧
    ∀ z ∈ xs, increment z u v (f z) d ≤ (run f u v d xs a b).2 := by
  induction xs generalizing a b with
  | nil => simp [run]
  | cons z zs ih =>
    obtain ⟨h,h',hz⟩ := ih (a + price z u v (f z)) (max b (increment z u v (f z) d))
    simp only [List.map_cons,List.sum_cons,run,List.mem_cons]
    refine ⟨by rw [← h,Nat.add_assoc],le_trans (le_max_left _ _) h',?_⟩
    rintro w (rfl | hw)
    · exact le_trans (le_max_right _ _) h'
    · exact hz w hw
theorem bounds {e : Entry} (he : e.shape = 2) (i : ℕ) {u v d : ℕ}
    {x : Grid → ℕ} {f : C → ℕ} (h : ∀ z, f (make e i z) = x z)
    (hl : ∀ z, x z ≤ 32) (hd : d ≤ 108) :
    value F (P e i u v) x ≤ (run f u v d (cells e i) 0 0).1 ∧
    gain F (P e i u v) x d ≤ (run f u v d (cells e i) 0 0).2 := by
  obtain ⟨h₀,_,h₁⟩ := run_bound f u v d (cells e i) 0 0
  constructor
  · rw [← h₀,Nat.zero_add]
    unfold value F
    rw [← Local25.cells_set]
    apply le_trans (Local25.listUpper _ _)
    unfold cells
    rw [List.map_map]
    apply le_of_eq
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    have := hl z
    dsimp only [Function.comp_apply]
    rw [h,price_eq he _ _ _ _ _ (by omega)]
  · apply Finset.sup_le
    intro z hz
    have hm : z ∈ Local25.cells25 1120 := List.mem_toFinset.mp (by rw [Local25.cells_set]; exact hz)
    specialize h₁ (make e i z) (List.mem_map.mpr ⟨z,hm,rfl⟩)
    have := hl z
    rw [increment,h,price_eq he _ _ _ _ _ (by omega),price_eq he _ _ _ _ _ (by omega)] at h₁
    exact h₁
end
end High27
#print axioms High27.bounds
