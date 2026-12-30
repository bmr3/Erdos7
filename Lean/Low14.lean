import NestedBill14

/-! Only the low residue pair modulo nine and five is relevant in the
upper bill. This statement is independent of any geometry of a cover. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverReserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {n a b : ℕ} {d t : Table n} {F : Frame}

theorem possible_iff (d t : Table n) (F : Frame) (z : Grid) (i : Fin n) :
    possible d t F z i ↔
      F.row z.1 ≡ t i 0 [MOD 3^(min 2 (d i 0))] ∧
      F.col z.2 ≡ t i 1 [MOD 5^(min 1 (d i 1))] := by
  have axis_iff (p r m c u : ℕ) (hc : c < p^r) :
      (∃ x, x % p^r = c ∧ x ≡ u [MOD p^m]) ↔ c ≡ u [MOD p^(min r m)] := by
    constructor
    · rintro ⟨x,hx,he⟩
      have e : x ≡ c [MOD p^r] := hx.trans (Nat.mod_eq_of_lt hc).symm
      exact (e.of_dvd (pow_dvd_pow p (min_le_left _ _))).symm.trans
        (he.of_dvd (pow_dvd_pow p (min_le_right _ _)))
    · rcases le_total r m with h|h
      · rw [min_eq_left h]
        intro he
        exact ⟨u,Eq.trans he.symm (Nat.mod_eq_of_lt hc),Nat.ModEq.refl _⟩
      · rw [min_eq_right h]
        exact fun he => ⟨c,Nat.mod_eq_of_lt hc,he⟩
  rw [← axis_iff 3 2 _ _ _ (F.row_lt _),← axis_iff 5 1 _ _ _ (F.col_lt _)]
  exact ⟨fun ⟨x,y,hx,hy,h⟩ => ⟨⟨x,hx,h.1⟩,y,hy,h.2⟩,
    fun ⟨⟨x,hx,h⟩,y,hy,g⟩ => ⟨x,y,hx,hy,h,g⟩⟩

abbrev LowPositions (n : ℕ) := Fin n → Fin 9 × Fin 5

def low (t : Table n) : LowPositions n :=
  fun i => (⟨t i 0 % 9,Nat.mod_lt _ (by decide)⟩,⟨t i 1 % 5,Nat.mod_lt _ (by decide)⟩)

def layerMask (d : Table n) (P : LowPositions n) (F : Frame) (z : Grid)
    (u v : ℕ) (i : Fin n) : ℝ :=
  if (F.row z.1 ≡ (P i).1.val [MOD 3^(min 2 (d i 0))] ∧
      F.col z.2 ≡ (P i).2.val [MOD 5^(min 1 (d i 1))]) ∧
      d i 0 ≤ u+2 ∧ d i 1 ≤ v+1 then 1 else 0

theorem mask_eq (d t : Table n) (F : Frame) (z : Grid) (u v : ℕ) :
    nestedWeights d t F z u v = layerMask d (low t) F z u v := by
  funext i
  have h (p r m c w : ℕ) : c ≡ w [MOD p^(min r m)] ↔ c ≡ w % p^r [MOD p^(min r m)] := by
    have he : w % p^r ≡ w [MOD p^r] := Nat.mod_mod _ _
    have hs := he.of_dvd (pow_dvd_pow p (min_le_left r m))
    exact ⟨fun e => e.trans hs.symm,fun e => e.trans hs⟩
  simp only [nestedWeights,layerMask,low,possible_iff,Nat.sub_le_iff_le_add,
    h 3 2 (d i 0) (F.row z.1) (t i 0),h 5 1 (d i 1) (F.col z.2) (t i 1)]
  rfl

def Site.vertex (S : Site F) (a b : ℕ) (d : Table n) (P : LowPositions n)
    (s : ℕ) (W : Rule) (k : Fin 140) :=
  ∑ z ∈ F.active, layerCharge S s z a b (fun u v => W.rate z d (layerMask d P F z u v)) k

theorem Region.vertex_eq (R : Region F d t a b) (s : ℕ) (W : Rule) (k : Fin 140) :
    R.vertexBill s W k = R.toSite.vertex a b d (low t) s W k := by
  simp only [Region.vertexBill,Site.vertex,mask_eq]

end
end OddCoverShape
#print axioms OddCoverShape.possible_iff
#print axioms OddCoverShape.Region.vertex_eq
