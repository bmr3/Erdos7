import Pay19
import Positive19
import Weight19

/-! A column exchange may start at unequal loads. A shifted target is
safe when the mass increases, when the rate is integral at full mass,
or when the source is absent. A pure permutation is always safe at
identical weights and equal loads. -/
namespace OddCoverRows19
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots OddCoverAxes OddCoverRows18
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem paired19 (r : Profile15) {a b α β L M : ℕ} (T D : ℕ)
    (ha : a ∈ choices) (hb : b ∈ choices) (hm : a ≤ b)
    (hα : α ≤ 16) (hβ : a = 0 ∨ α ≤ β)
    (hl : L ≤ M) (hs : L = M ∨ a = 0 ∨ a < b ∨ b = 154) :
    Pays (fun n => α * curve r a n) (fun n => β * curve r b n) L M T D := by
  have mono (k c : ℕ) : Monotone (fun n => k * curve r c n) :=
    fun _ _ h => Nat.mul_le_mul_left k (curve_mono r c h)
  by_cases ha0 : a = 0
  · apply pays_of_inc T D (mono ..) (mono ..)
    intro m _ t
    simp [inc,ha0,curve]
  have hαβ := hβ.resolve_left ha0
  obtain ⟨h1,h2,h3⟩ := spread ha (by omega) hb hm
  by_cases h : a = b ∧ α = β ∧ L = M
  · obtain ⟨rfl,rfl,rfl⟩ := h
    unfold Pays
    omega
  apply pays_of_inc T D (mono ..) (mono ..)
  intro m hM t
  rcases h3 with he|he
  · subst b
    have hp : a = 154 ∨ α < β := by omega
    rw [curve_as_bill r (by omega : 0 < a)]
    exact parallel_rise _ (fun i => coeff19 r false i) h1 hα hαβ hp (hl.trans hM) t
  · have hr := steps (d:=1) r h1 h2 hm (Or.inl rfl) (Or.inl he) (hl.trans hM) t
    simp only [one_mul] at hr
    simp only [inc,← Nat.mul_sub]
    exact Nat.mul_le_mul hαβ hr

theorem cellPays (g : ℕ) (r : Profile15) (p : Places) (u v : ℕ) (i : Row)
    (c j : Col) (L M T D : ℕ) (hm : mass g i c ≤ mass g i j)
    (hy : mass g i c = 0 ∨ v ≠ 0 ∨
      colUnit (frame16 (g/560)).b p (i,j) ≤ colUnit (frame16 (g/560)).b p (i,c))
    (hl : L ≤ M)
    (hs : L = M ∨ mass g i c = 0 ∨ mass g i c < mass g i j ∨ mass g i j = 154) :
    let F := frame16 (g/560)
    let P := weighted (leadingSite F p) 0 (vertexCode p) (tariff18 g F r) u v
    Pays (cell F P (i,c)) (cell F P (i,j)) L M T D := by
  dsimp only
  rw [scaled_eq,scaled_eq]
  simp only [factor,Nat.mul_assoc,rowUnit]
  apply scaled_pays
  apply paired19 _ _ _ (mass_cases ..).1 (mass_cases ..).1 hm _ _ hl hs
  · cases v <;> simp [topY]
  · rcases hy with h|h|h
    · exact Or.inl h
    · right
      cases v <;> simp_all only [ne_eq,not_true_eq_false,topY,le_refl]
    · right
      cases v
      · exact Nat.sub_le_sub_left h _
      · exact le_rfl

end
end OddCoverRows19
#print axioms OddCoverRows19.paired19
#print axioms OddCoverRows19.cellPays
