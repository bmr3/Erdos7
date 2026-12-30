import Prune18

/-! Column and block elimination for the 12 by 9 peak.
In a mixed projection the unrestricted coordinate may change. Both mixed
projections have coefficient zero at v = 0, whereas the fully constrained
projection must be checked there too. The retained pair z is fixed across
all layers and rows of the short sum. -/
namespace OddCoverRows19
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverInteger OddCoverCoarse
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

def D (F : Frame) (P : Price) (t : Places) (y z : VertY) :=
  ∀ u < 12, ∀ v < 9, ∀ (b : Fin 2) (i : Row),
    candidate F (weighted (leadingSite F t) 0 (vertexCode t) P u v) b u v (i,y) ≤
    candidate F (weighted (leadingSite F t) 0 (vertexCode t) P u v) b u v (i,z)

def Dpos (F : Frame) (P : Price) (t : Places) (y z : VertY) :=
  ∀ u < 12, ∀ v < 9, 0 < v → ∀ (b : Fin 2) (i : Row),
    candidate F (weighted (leadingSite F t) 0 (vertexCode t) P u v) b u v (i,y) ≤
    candidate F (weighted (leadingSite F t) 0 (vertexCode t) P u v) b u v (i,z)

def H (F : Frame) (P : Price) (t : Places) (y z : VertY) :=
  D F P t y z ∧
    (∀ k, ∃ K, Dpos F P t (y.1,k) (z.1,K)) ∧
    (∀ c, ∃ C, Dpos F P t (c,y.2) (C,z.2))

def CoversY (F : Frame) (P : Price) (t : Places) (T : Finset VertY) :=
  ∀ y, y ∉ T → ∃ z ∈ T, H F P t y z

private lemma join_active {n : ℕ} {f g : Bool → ℕ}
    (h : ∀ a, (a = false → 0 < n) → f a ≤ g a) :
    joinN n f ≤ joinN n g := by
  have ht := h true (by simp)
  by_cases hn : n = 0
  · simpa [joinN, hn] using ht
  exact Nat.add_le_add ht (Nat.mul_le_mul_left _ (h false (fun _ => Nat.pos_of_ne_zero hn)))

theorem H.coarse_le {F : Frame} {P : Price} {t : Places} {y z : VertY}
    (h : H F P t y z) (u : ℕ) (hu : u < 12) (v : ℕ) (hv : v < 9) (b : Fin 2) (i : Row) :
    coarse F (weighted (leadingSite F t) 0 (vertexCode t) P u v) (b,i,y) u v ≤
    coarse F (weighted (leadingSite F t) 0 (vertexCode t) P u v) (b,i,z) u v := by
  refine join_active fun a _ => join_active fun c vc => join_active fun d vd => Finset.sup_le ?_
  rintro ⟨r,j,k⟩ hr
  obtain ⟨ha,hc,hd⟩ := (mem_filter.mp hr).2
  let f := candidate F (weighted (leadingSite F t) 0 (vertexCode t) P u v) b u v
  cases c <;> cases d
  · exact le_sup (f:=f) (mem_filter.mpr ⟨mem_univ _,ha,by simp,by simp⟩ :
      (r,j,k) ∈ allowedPlaces (b,i,z) a false false)
  · have he : k = y.2 := hd rfl
    subst k
    obtain ⟨J,hm⟩ := h.2.2 j
    exact (hm u hu v hv (vc rfl) b r).trans (le_sup (f:=f)
      (mem_filter.mpr ⟨mem_univ _,ha,by simp,fun _ => rfl⟩ :
        (r,J,z.2) ∈ allowedPlaces (b,i,z) a false true))
  · have he : j = y.1 := hc rfl
    subst j
    obtain ⟨K,hm⟩ := h.2.1 k
    exact (hm u hu v hv (vd rfl) b r).trans (le_sup (f:=f)
      (mem_filter.mpr ⟨mem_univ _,ha,fun _ => rfl,by simp⟩ :
        (r,z.1,K) ∈ allowedPlaces (b,i,z) a true false))
  · have hj : j = y.1 := hc rfl
    have hk : k = y.2 := hd rfl
    subst j k
    exact (h.1 u hu v hv b r).trans (le_sup (f:=f)
      (mem_filter.mpr ⟨mem_univ _,ha,fun _ => rfl,fun _ => rfl⟩ :
        (r,z) ∈ allowedPlaces (b,i,z) a true true))

theorem H.short_le {F : Frame} {P : Price} {t : Places} {y z : VertY}
    (h : H F P t y z) (b : Fin 2) (i : Row) :
    rawShort F 12 9 P (b,i,y) t ≤ rawShort F 12 9 P (b,i,z) t := by
  apply sum_le_sum
  intro u hu
  apply sum_le_sum
  intro v hv
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
    (h.coarse_le u (mem_range.mp hu) v (mem_range.mp hv) b i) _) _)

theorem prune_both {F : Frame} {P : Price} {t : Places} {S : Finset Row} {T : Finset VertY}
    (hr : rawPeak F 12 9 P t =
      (univ.filter fun q : Quad => q.2.1 ∈ S).sup (fun q => rawShort F 12 9 P q t))
    (ht : CoversY F P t T) :
    rawPeak F 12 9 P t =
      (univ.filter fun q : Quad => q.2.1 ∈ S ∧ q.2.2 ∈ T).sup (fun q => rawShort F 12 9 P q t) := by
  apply le_antisymm
  · rw [hr]
    apply Finset.sup_le
    rintro ⟨b,i,y⟩ hi
    have hs : i ∈ S := (mem_filter.mp hi).2
    by_cases hy : y ∈ T
    · exact le_sup (f:=fun q => rawShort F 12 9 P q t)
        (mem_filter.mpr ⟨mem_univ (b,i,y),hs,hy⟩)
    obtain ⟨z,hz,h⟩ := ht y hy
    exact (h.short_le b i).trans (le_sup (f:=fun q => rawShort F 12 9 P q t)
      (mem_filter.mpr ⟨mem_univ (b,i,z),hs,hz⟩))
  · exact Finset.sup_le fun q _ => le_sup (f:=fun r => rawShort F 12 9 P r t) (mem_univ q)

end
end OddCoverRows19
#print axioms OddCoverRows19.prune_both
