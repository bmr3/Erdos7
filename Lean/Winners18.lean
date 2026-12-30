import ReadTiles18

/-! Attainment within the 24-class bound. A short list of the computed
slices is enough. In particular this step never assumes that the original
maximum over 280 marks equals the upper relaxation. -/
namespace OddCoverAxes.Scan18
noncomputable section

def won (a : Fields) (L : List Fields) : Bool :=
  (List.finRange 5).all fun x => (List.finRange 4).all fun y =>
    (List.finRange 7).all fun z => L.any fun q => q.totals.eval (x,y,z) == cap a (x,y,z)

def Sharp (a : Fields) := ∀ p : Cube, ∃ j, (cut 1 11 8 (layer a j)).eval p = cap a p

theorem sharp_of_won {a : Fields} {n : ℕ} (H : Valid a n) (L : List Fields)
    (hw : won a L = true) (hs : ∀ q ∈ L, ∃ j, agree a n j q = true) : Sharp a := by
  simp only [won,List.all_eq_true,List.any_eq_true,List.mem_finRange,true_implies,
    beq_iff_eq] at hw
  intro p
  obtain ⟨q,hq,he⟩ := hw p.1 p.2.1 p.2.2
  obtain ⟨j,hj⟩ := hs q hq
  rw [agree,Bool.and_eq_true] at hj
  exact ⟨j,by rw [H.layer_eq,sliceTest_eq hj.1]; exact he⟩

end
end OddCoverAxes.Scan18
#print axioms OddCoverAxes.Scan18.sharp_of_won
