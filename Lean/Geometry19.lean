import Column19
import Transfer19
import Projection19
import Restricted19

/-! Local comparisons on the original prices, including both mixed
projections. Flat comparisons are needed only at positive column depth. -/
namespace OddCoverRows19
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots OddCoverAxes OddCoverRows18
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def terms (g : ℕ) (r : Profile15) := tariff18 g (frame16 (g/560)) r

theorem row_prices19 (g : ℕ) (r : Profile15) (p : Places) :
    PriceTests g (terms g r) p := curve_prices (curves19 r) g p

theorem row_short19 {g : ℕ} (r : Profile15) (p : Places) {i j : Row}
    (h : Dominates g p.1 i j) (b : Fin 2) (y : VertY) :
    rawShort (frame16 (g/560)) 12 9 (terms g r) (b,i,y) p ≤
    rawShort (frame16 (g/560)) 12 9 (terms g r) (b,j,y) p := by
  by_cases he : i = j
  · rw [he]
  have H := row_prices19 g r p i j he h
  apply sum_le_sum
  intro u hu
  apply sum_le_sum
  intro v hv
  have mv := (H u (mem_range.mp hu) v (mem_range.mp hv)).move he h.2.1
  exact Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (coarse_move mv b y) _) _)

def policy (g : ℕ) (p : Places) (flat : Bool) : OddCoverRows19.Rule := fun i c j k =>
  mass g i c ≤ mass g i j ∧
    (mass g i c = 0 ∨ flat = true ∨
      colUnit (frame16 (g/560)).b p (i,j) ≤ colUnit (frame16 (g/560)).b p (i,c)) ∧
    (k = 0 ∨ mass g i c = 0 ∨ mass g i c < mass g i j ∨ mass g i j = 154)

theorem layer_policy (g : ℕ) (r : Profile15) (p : Places) (u v : ℕ)
    {flat : Bool} (hv : flat = true → 0 < v) :
    let F := frame16 (g/560)
    LayerTests F (policy g p flat)
      (weighted (leadingSite F p) 0 (vertexCode p) (terms g r) u v) u v := by
  dsimp only
  rintro i c j k m ⟨hm,hy,hs⟩ _ L
  refine cellPays g r p u v i c j _ _ _ _ hm ?_ (Nat.le_add_right ..) ?_
  · exact hy.imp_right (fun h => h.imp_left (fun hh => (hv hh).ne'))
  · exact hs.imp_left (by rintro rfl; simp)

def geometry (g : ℕ) (p : Places) (s t : VertY) :=
  let F := frame16 (g/560)
  let flat := Reaches F (policy g p true)
  Reaches F (policy g p false) s t ∧
    (∀ k, ∃ K, flat (s.1,k) (t.1,K)) ∧
    (∀ c, ∃ C, flat (c,s.2) (C,t.2))

theorem geometry_sound {g : ℕ} {p : Places} {s t : VertY} (r : Profile15)
    (h : geometry g p s t) : H (frame16 (g/560)) (terms g r) p s t := by
  have flat {a b : VertY} (hr : Reaches (frame16 (g/560)) (policy g p true) a b) :
      Dpos (frame16 (g/560)) (terms g r) p a b :=
    fun u _ v _ hv => compares (layer_policy g r p u v (flat:=true) (fun _ => hv)) hr
  refine ⟨fun u _ v _ => compares (layer_policy g r p u v (flat:=false) (by simp)) h.1,?_,?_⟩
  · intro k
    obtain ⟨K,hK⟩ := h.2.1 k
    exact ⟨K,flat hK⟩
  · intro c
    obtain ⟨C,hC⟩ := h.2.2 c
    exact ⟨C,flat hC⟩

def trimmed (w : ℕ) (p : Places) (T : Finset VertY) :=
  (univ : Finset (Fin 2)) ×ˢ ((kept w p.1).toFinset ×ˢ T)

theorem trimmed_eq {g w : ℕ} {r : Profile15} (hw : (g,w) ∈ plans19 r)
    (p : Places) {T : Finset VertY} (hc : CoversY (frame16 (g/560)) (terms g r) p T) :
    continuation18 g r p =
      (trimmed w p T).sup (fun q => rawShort (frame16 (g/560)) 12 9 (terms g r) q p) := by
  have he : trimmed w p T =
      univ.filter fun q : Quad => q.2.1 ∈ (kept w p.1).toFinset ∧ q.2.2 ∈ T := by
    ext q
    simp [trimmed]
  rw [he]
  refine prune_both ?_ hc
  have he' : (univ.filter fun q : Quad => q.2.1 ∈ (kept w p.1).toFinset) = candidates19 w p := by
    ext q
    simp [candidates19]
  rw [he']
  exact on_plan19 hw p

end
end OddCoverRows19
#print axioms OddCoverRows19.row_short19
#print axioms OddCoverRows19.geometry_sound
#print axioms OddCoverRows19.trimmed_eq
