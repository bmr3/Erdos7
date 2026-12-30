import Masses15

/-! Enlarge the rectangular set of cofactor exponents to a uniform box,
then enumerate its seven coordinates in the order used by the prices. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverShape OddCoverMixed OddCoverMargin
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

def fixedQ : List (ℕ × ℝ) :=
  [(11,5/3),(13,3/2),(17,8/5),(19,9/5),(23,11/5),(29,7/3)]

def enumPrice (H : ℕ) : List (ℕ × ℝ) → (List Digit → ℝ) → ℝ
  | [], F => F []
  | (p,c)::qs, F => ∑ e ∈ range (H+1), enumPrice H qs (fun ds => F (⟨p,c,e⟩::ds))

private abbrev Seven := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def packing (v : Tail7) : Seven := (v 0,v 1,v 2,v 3,v 4,v 5,v 6)

private lemma packing_inj : Function.Injective packing := by
  intro v w he
  simp only [packing,Prod.mk.injEq] at he
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := he
  funext j
  fin_cases j <;> assumption

private def decode (t : Seven) : List Digit :=
  [⟨11,5/3,t.2.1⟩,⟨13,3/2,t.2.2.1⟩,⟨17,8/5,t.2.2.2.1⟩,
   ⟨19,9/5,t.2.2.2.2.1⟩,⟨23,11/5,t.2.2.2.2.2.1⟩,⟨29,7/3,t.2.2.2.2.2.2⟩]

private def sevenBox (H : ℕ) : Finset Seven :=
  let R := range (H+1)
  R ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ R)))))

private lemma sevenBox_sum (H : ℕ) (G : ℕ → List Digit → ℝ) :
    ∑ t ∈ sevenBox H, G t.1 (decode t) =
      ∑ e ∈ range (H+1), enumPrice H fixedQ (G e) := by
  simp only [sevenBox,sum_product,fixedQ,enumPrice,decode]

private lemma packing_subset : tailBox.image packing ⊆ sevenBox 12 := by
  intro t ht
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
  simp only [tailBox,Fintype.mem_piFinset,mem_range] at hv
  have hu : ∀ j : Fin 7, compact14 ⟨j.val+2,by omega⟩ ≤ 12 := by decide +kernel
  have h (j : Fin 7) : v j < 12+1 := lt_of_lt_of_le (hv j) (Nat.succ_le_succ (hu j))
  simp only [sevenBox,mem_product,packing,mem_range]
  exact ⟨h 0,h 1,h 2,h 3,h 4,h 5,h 6⟩

theorem box_le_enum (G : ℕ → List Digit → ℝ) (hg : ∀ e qs, 0 ≤ G e qs) :
    ∑ v ∈ tailBox, G (v 0) (tailDigits v) ≤
      ∑ e ∈ range (12+1), enumPrice 12 fixedQ (G e) := by
  rw [← sevenBox_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg packing_subset (fun t _ _ => hg t.1 (decode t)))
  rw [sum_image packing_inj.injOn]
  exact le_rfl

end
end OddCoverSlots
#print axioms OddCoverSlots.box_le_enum
