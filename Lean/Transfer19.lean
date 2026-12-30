import Pay19

/-! Transfer a whole charge of one or two column units between cells in
a fixed row. A sequence of such steps may use intermediate placements
that do not themselves arise from a column/block pair. Only the endpoints
must agree with the requested marks, and only on active cells. -/
namespace OddCoverRows19
open Finset OddCoverLive OddCoverShape OddCoverInteger OddCoverRows18
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

abbrev Rule := Row → Col → Col → ℕ → Prop

def LayerTests (F : Frame) (A : Rule) (P : Price) (u v : ℕ) :=
  ∀ r i j k m, A r i j k →
    ((k = 0 ∧ (m = 1 ∨ m = 2)) ∨ (k = 1 ∧ m = 1)) → ∀ L : ℕ,
    Pays (cell F P (r,i)) (cell F P (r,j)) L (L+k*(v+1)) (m*(v+1)) ((u+1)*(v+1))

def Step (A : Rule) (x y : Array2) :=
  ∃ (r : Row) (i j : Col) (k m : ℕ), i ≠ j ∧ A r i j k ∧
    ((k = 0 ∧ (m = 1 ∨ m = 2)) ∨ (k = 1 ∧ m = 1)) ∧
    x (r,i) = m ∧ x (r,j) = k ∧ y (r,i) = 0 ∧ y (r,j) = k+m ∧
    ∀ z : Grid, z ≠ (r,i) → z ≠ (r,j) → x z = y z

def Represents (F : Frame) (s : VertY) (x : Array2) :=
  ∀ z ∈ F.active, x z = (if s.1 = z.2 then 1 else 0) + (if s.2 = F.block z then 1 else 0)

def Reaches (F : Frame) (A : Rule) (s t : VertY) :=
  ∃ x y, Represents F s x ∧ Represents F t y ∧ Relation.ReflTransGen (Step A) x y

private def cost (F : Frame) (P : Price) (D : ℕ) (x : Array2) :=
  OddCoverInteger.value F P x + gain F P x D

private lemma splitSum (A : Array2) {i j : Grid} (hne : i ≠ j) :
    ∑ z, A z = (∑ z ∈ ((univ : Finset Grid).erase i).erase j, A z) + (A i + A j) := by
  have hj : j ∈ (univ : Finset Grid).erase i := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  have h1 := sum_erase_add _ A (mem_univ i)
  have h2 := sum_erase_add _ A hj
  omega

private lemma transfer {F : Frame} {P : Price} {D : ℕ} {x y : Array2}
    {i j : Grid} (hne : i ≠ j) (same : ∀ z : Grid, z ≠ i → z ≠ j → x z = y z)
    {L M T : ℕ} (hxi : x i = L+T) (hxj : x j = M) (hyi : y i = L) (hyj : y j = M+T)
    (hp : Pays (cell F P i) (cell F P j) L M T D) :
    cost F P D x ≤ cost F P D y := by
  have hm :
      (∑ z ∈ ((univ : Finset Grid).erase i).erase j, val F P x z) =
      (∑ z ∈ ((univ : Finset Grid).erase i).erase j, val F P y z) := by
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hj,hi⟩ := mem_erase.mp hz
    simp only [val_cell,same z (mem_erase.mp hi).1 hj]
  unfold cost
  rw [total_grid,total_grid,splitSum _ hne,splitSum (val F P y) hne,hm]
  have hn : val F P x i + val F P x j ≤ val F P y i + val F P y j := by
    simp only [val_cell,hxi,hxj,hyi,hyj]
    exact hp.1
  obtain ⟨z,hz,he⟩ := Finset.exists_mem_eq_sup F.active F.inhabited_active (jump P x D)
  have he' : gain F P x D = bonus F P x D z := by
    simp only [gain,bonus,onGrid,hz,if_true,he]
  by_cases ht : z = i ∨ z = j
  · have hb : gain F P x D ≤ max (bonus F P x D i) (bonus F P x D j) := by
      rw [he']
      rcases ht with rfl|rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hc : max (bonus F P y D i) (bonus F P y D j) ≤ gain F P y D :=
      max_le (bonus_le ..) (bonus_le ..)
    have hd : val F P x i + val F P x j + max (bonus F P x D i) (bonus F P x D j) ≤
        val F P y i + val F P y j + max (bonus F P y D i) (bonus F P y D j) := by
      simp only [val_cell,bonus_cell,hxi,hxj,hyi,hyj]
      exact hp.2
    omega
  · have hb : gain F P x D ≤ gain F P y D := by
      rw [he',show bonus F P x D z = bonus F P y D z by
        simp only [bonus_cell,same z (not_or.mp ht).1 (not_or.mp ht).2]]
      exact bonus_le ..
    omega

private def loads (b : Fin 2) (u v : ℕ) (i : Row) (x : Array2) : Array2 :=
  fun z => 1 + (if b = branch z.1 then 1 else 0) + (if i = z.1 then u+1 else 0) + x z * (v+1)

private lemma endpoint {F : Frame} {s : VertY} {x : Array2}
    (h : Represents F s x) (P : Price) (b : Fin 2) (u v : ℕ) (i : Row) :
    candidate F P b u v (i,s) = cost F P ((u+1)*(v+1)) (loads b u v i x) := by
  have hh (z : Grid) (hz : z ∈ F.active) : base F b u v (i,s) z = loads b u v i x z := by
    simp only [base,loads,h z hz]
    split_ifs <;> simp only [zero_add,add_zero,zero_mul,one_mul,add_mul,add_assoc]
  unfold candidate cost OddCoverInteger.value gain
  dsimp only
  congr 1
  · exact sum_congr rfl fun z hz => by rw [hh z hz]
  · exact sup_congr rfl fun z hz => by simp only [jump,hh z hz]

theorem compares {F : Frame} {A : Rule} {P : Price} {u v : ℕ} {s t : VertY}
    (h : LayerTests F A P u v) (hr : Reaches F A s t) (b : Fin 2) (i : Row) :
    candidate F P b u v (i,s) ≤ candidate F P b u v (i,t) := by
  obtain ⟨x,y,hx,hy,path⟩ := hr
  rw [endpoint hx,endpoint hy]
  clear hx hy
  induction path with
  | refl => exact le_rfl
  | @tail z y _ hs ih =>
    obtain ⟨r,c,j,k,m,hne,ha,hkm,hxc,hxj,hyc,hyj,same⟩ := hs
    let L := 1 + (if b = branch r then 1 else 0) + (if i = r then u+1 else 0)
    refine ih.trans (transfer (i:=(r,c)) (j:=(r,j)) (by simp [hne]) ?_ ?_ ?_ ?_ ?_
      (h r c j k m ha hkm L))
    · intro a hc hj
      simp only [loads,same a hc hj]
    · simp only [loads,hxc,L]
    · simp only [loads,hxj,L]
    · simp only [loads,hyc,zero_mul,add_zero,L]
    · simp only [loads,hyj,add_mul,add_assoc,L]

end
end OddCoverRows19
#print axioms OddCoverRows19.compares
