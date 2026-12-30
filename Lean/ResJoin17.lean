import ResDP17
/-! A valid six-layer certificate gives both real coefficients for
one hinge, including the leading positive-exponent case. -/
namespace OddCoverResidual
open OddCoverSlots
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

lemma transfer (j : Fin 6) (b : Batch) (h : verify (j.val + 1) b = true) (a : Bool) :
    completedResidual (a,j) = basis (if a then b.t1 else b.t0) := by
  simp only [verify,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h6,h5⟩,h4⟩,h3⟩,h2⟩,h1⟩,h0⟩,h7⟩ := h
  have v7 := start (j.val+1)
  have v6 := move 29 (quo (num 7) 3) _ _ _ (by decide) v7 h6
  have v5 := move 23 (quo (num 11) 5) _ _ _ (by decide) v6 h5
  have v4 := move 19 (quo (num 9) 5) _ _ _ (by decide) v5 h4
  have v3 := move 17 (quo (num 8) 5) _ _ _ (by decide) v4 h3
  have v2 := move 13 (quo (num 3) 2) _ _ _ (by decide) v3 h2
  have v1 := move 11 (quo (num 5) 3) _ _ _ (by decide) v2 h1
  have he : Good (j.val+1) fixedQ b.w1 := by
    simpa only [fixedQ,val_quo,val_num,Nat.cast_ofNat] using v1
  cases a
  · exact final_eq _ _ _ he h0
  · exact final_eq _ _ _ he h7

end OddCoverResidual
#print axioms OddCoverResidual.transfer
