import Linear26
namespace OddCoverTail26
open OddCoverReserve OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked OddCoverInteger Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option Elab.async false
attribute [local irreducible] frame16 index factor coefficient
abbrev vec := Grid → ℕ

structure Tot where
  zero : ℕ
  one : ℕ
  row : ℕ
  cross : ℕ
  bl : ℕ
  hit : ℕ

def side (t : Tot) (b : Fin 2) := if b = 0 then t.zero else t.one

def envelope (t : Tot) (b : Fin 2) (u v : ℕ) :=
  (side t b + t.row * (u+1) + t.cross * (v+1) + t.bl * (v+1) + t.hit * ((u+1)*(v+1))) * C

def sumDir {n : ℕ} (D : Grid → Fin n) (W : vec) (k : Fin n) (z : Grid) :=
  if k = D z then W z else 0

def validDir {n : ℕ} (D : Grid → Fin n) (g : ℕ) (W : vec) (f : Fin n → ℕ) :=
  (List.finRange n).all fun k => decide (((Local25.cells25 g).map (sumDir D W k)).sum ≤ f k)

def validTot (g : ℕ) (W : vec) (t : Tot) :=
  validDir (fun z => branch z.1) g W (side t) &&
  validDir Prod.fst g W (fun _ => t.row) &&
  validDir Prod.snd g W (fun _ => t.cross) &&
  validDir (frame16 (g/560)).block g W (fun _ => t.bl) &&
  (Local25.cells25 g).all fun z => decide (W z ≤ t.hit)

theorem sum_scalar (s : Finset Grid) (f : Grid → ℕ) (a : ℕ) :
    (∑ z ∈ s, f z)*a = ∑ z ∈ s, f z * a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert z s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,Nat.add_mul,ih]

theorem proj_bound {n : ℕ} {D : Grid → Fin n} {W : vec} {g : ℕ} {f : Fin n → ℕ}
    (hv : validDir D g W f = true) (k : Fin n) (a : ℕ) :
    ∑ z ∈ (frame16 (g/560)).active, W z * (if k = D z then a else 0) ≤ f k * a := by
  have ht := of_decide_eq_true (List.all_eq_true.mp hv k (List.mem_finRange k))
  have he (z : Grid) : W z * (if k = D z then a else 0) = sumDir D W k z * a := by
    by_cases h : k = D z <;> simp only [sumDir,h,if_true,if_false,Nat.zero_mul,Nat.mul_zero]
  simp only [he,← sum_scalar]
  rw [← Local25.cells_set]
  exact Nat.mul_le_mul_right _ ((Local25.listUpper _ _).trans ht)

theorem bound {g : ℕ} {W : vec} {t : Tot} (ht : validTot g W t = true)
    (P : OddCoverInteger.Price) (hw : ∀ z ∈ (frame16 (g/560)).active, ∀ n,
      P z n = W z * (C*(n-1))) (b : Fin 2) (u v : ℕ) (s : Places) :
    candidate (frame16 (g/560)) P b u v s ≤ envelope t b u v := by
  simp only [validTot,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,hm⟩ := ht
  let F := frame16 (g/560)
  let X := base F b u v s
  let d := (u+1)*(v+1)
  have hpre (z : Grid) (hz : z ∈ F.active) :
      P z (X z) =
       (W z * (if b = branch z.1 then 1 else 0) + W z * (if s.1 = z.1 then u+1 else 0) +
        W z * (if s.2.1 = z.2 then v+1 else 0) + W z * (if s.2.2 = F.block z then v+1 else 0)) * C := by
    rw [hw z hz,Nat.mul_comm C,← Nat.mul_assoc]
    have hx : X z - 1 =
        (if b = branch z.1 then 1 else 0) + (if s.1 = z.1 then u+1 else 0) +
        (if s.2.1 = z.2 then v+1 else 0) + (if s.2.2 = F.block z then v+1 else 0) := by
      unfold X base;omega
    rw [hx,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  have hval : value F P X ≤ (side t b + t.row * (u+1) + t.cross * (v+1) + t.bl * (v+1))*C := by
    unfold value
    rw [Finset.sum_congr rfl hpre,← sum_scalar]
    simp only [Finset.sum_add_distrib]
    have hs := proj_bound h₀ b 1
    rw [Nat.mul_one] at hs
    exact Nat.mul_le_mul_right C (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hs
      (proj_bound h₁ s.1 (u+1))) (proj_bound h₂ s.2.1 (v+1))) (proj_bound h₃ s.2.2 (v+1)))
  have hg : gain F P X d ≤ t.hit*d*C := by
    apply Finset.sup_le
    intro z hz
    have hm' := hm z (List.mem_toFinset.mp (by rw [Local25.cells_set];exact hz))
    have hx : 1 ≤ X z := by unfold X base;omega
    rw [jump,hw z hz,hw z hz,show X z+d-1=X z-1+d by omega,Nat.mul_add,Nat.mul_add,
      Nat.add_sub_cancel_left,Nat.mul_comm C,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm')
  rw [envelope,Nat.add_mul]
  exact Nat.add_le_add hval hg
end
end OddCoverTail26
#print axioms OddCoverTail26.bound
