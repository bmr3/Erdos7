import SpatialCheck27
import HighMax27
namespace Spatial27
open OddCoverShape OddCoverGroups OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26
open OddCoverInteger OddCoverSymmetry25 Finset
open High27 (C load rest increment price run run_bound rangeSum table layer refineRow auxVal row_bound retrieve coarse refined range_le)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] frame16 first OddCoverTail26.index
abbrev F (e : Entry) := frame16 (560*e.shape/560)
abbrev P (e : Entry) (T : Curve) (i u v : ℕ) := weigh e i T u v

lemma cached (T : Curve) (e : Entry) (i : ℕ) (z : Grid) :
    (make (cache T) e i z).pr = ((List.range 141).map (T z)).toArray := by
  dsimp only [make,cache]
  rw [Array.getElem?_eq_getElem (by simp;omega),List.getElem_toArray,
    List.getElem_map,List.getElem_range,Option.getD_some]
  have eq : ((⟨(4*z.1.val+z.2.val)/4%5,by omega⟩,⟨(4*z.1.val+z.2.val)%4,by omega⟩) : Grid) = z :=
    Prod.ext (Fin.ext (by simp;omega)) (Fin.ext (by simp))
  rw [eq]

lemma price_eq (e : Entry) (T : Curve) (i : ℕ) (z : Grid)
    (u v n : ℕ) (hn : n < 141) :
    price (make (cache T) e i z) u v n = P e T i u v z n := by
  have hg : FastMark27.get ((make (cache T) e i z).pr) n = T z n := by
    rw [cached]
    unfold FastMark27.get
    rw [dif_pos (by simpa using hn),List.getElem_toArray,List.getElem_map,List.getElem_range]
  unfold price
  rw [hg]
  rcases u with _|_|u <;> cases v <;> rfl

lemma base_eq (e : Entry) (T : Curve) (i : ℕ) (q : Quad)
    (u v : ℕ) (s : Places) (z : Grid) :
    load q s u v (make (cache T) e i z) = base (F e) q.1 u v s z := by
  dsimp only [load,make,base]
  unfold F
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 560)]

lemma rest_eq (e : Entry) (T : Curve) (i : ℕ) (q : Quad)
    (u v : ℕ) (s : Places) (z : Grid) :
    rest q s u v (make (cache T) e i z) = restLoad (F e) q u v s z := by
  dsimp only [rest,make,restLoad,Quad.score]
  unfold F
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 560)]

theorem bounds (e : Entry) (T : Curve) (i : ℕ) {u v d : ℕ}
    {x : Grid → ℕ} {f : C → ℕ} (h : ∀ z, f (make (cache T) e i z) = x z)
    (hl : ∀ z, x z ≤ 32) (hd : d ≤ 108) :
    value (F e) (P e T i u v) x ≤ (run f u v d (cells (cache T) e i) 0 0).1 ∧
    gain (F e) (P e T i u v) x d ≤ (run f u v d (cells (cache T) e i) 0 0).2 := by
  obtain ⟨h₀,_,h₁⟩ := run_bound f u v d (cells (cache T) e i) 0 0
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
    rw [h,price_eq e T _ _ _ _ _ (by omega)]
  · apply Finset.sup_le
    intro z hz
    have hm : z ∈ Local25.cells25 (560*e.shape) := List.mem_toFinset.mp (by rw [Local25.cells_set]; exact hz)
    specialize h₁ (make (cache T) e i z) (List.mem_map.mpr ⟨z,hm,rfl⟩)
    have := hl z
    rw [increment,h,price_eq e T _ _ _ _ _ (by omega),price_eq e T _ _ _ _ _ (by omega)] at h₁
    exact h₁
end
end Spatial27
#print axioms Spatial27.bounds
