import Fast134
import Routes27
namespace Later27
open OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked OddCoverTail26 OddCoverTail26.OddCoverReserve
open OddCoverInteger Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option Elab.async false
attribute [local irreducible] frame16 OddCoverTail26.index coefficient

def cached {n : ℕ} (f : Fin n → ℕ) : Fin n → ℕ :=
  let xs := (List.finRange n).map f
  fun i => (xs[i.val]?).getD 0

theorem cached_eq {n : ℕ} (f : Fin n → ℕ) : cached f = f := by
  funext i
  simp only [cached,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp),List.getElem_finRange]
  rfl

def listBy {n : ℕ} (D : Grid → Fin n) (g : ℕ) (W : vec) :=
  (List.finRange n).map fun k => ((Local25.cells25 g).map (sumDir D W k)).sum

def totalBy {n : ℕ} (D : Grid → Fin n) (g : ℕ) (W : vec) : Fin n → ℕ :=
  cached fun k => ((Local25.cells25 g).map (sumDir D W k)).sum

theorem total_ok {n : ℕ} (D : Grid → Fin n) (g : ℕ) (W : vec) :
    validDir D g W (totalBy D g W) = true := by
  unfold totalBy
  rw [cached_eq]
  exact List.all_eq_true.mpr fun _ _ => decide_eq_true (Nat.le_refl _)

def topOn {α : Type} (xs : List α) (f : α → ℕ) := (xs.map f).foldr Nat.max 0

theorem topOn_ok {α : Type} {xs : List α} {a : α} (h : a ∈ xs) (f : α → ℕ) :
    f a ≤ topOn xs f := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl|hb
    · exact le_max_left _ _
    · exact (ih hb).trans (le_max_right _ _)

def collect (g : ℕ) (W : vec) : Sums :=
  let row := totalBy Prod.fst g W
  let col := totalBy Prod.snd g W
  let bl := totalBy (frame16 (g/560)).block g W
  ⟨listBy (fun z => branch z.1) g W,listBy Prod.fst g W,listBy Prod.snd g W,
    listBy (frame16 (g/560)).block g W,topOn (List.finRange 5) row,topOn (List.finRange 4) col,
    topOn (List.finRange 7) bl,topOn (Local25.cells25 g) W⟩

def exactUpper (t : Sums) (b : Fin 2) (u v : ℕ) (s : Places) :=
  (t.arm b + t.row s.1 * (u+1) + t.col s.2.1 * (v+1) + t.block s.2.2 * (v+1) +
    t.hit * ((u+1)*(v+1))) * C

theorem detail_bound {g : ℕ} (W : vec)
    (P : OddCoverInteger.Price) (hw : ∀ z ∈ (frame16 (g/560)).active, ∀ n,
      P z n = W z * (C*(n-1))) (b : Fin 2) (u v : ℕ) (s : Places) :
    candidate (frame16 (g/560)) P b u v s ≤ exactUpper (collect g W) b u v s := by
  let t := collect g W
  have h₀ := total_ok (fun z => branch z.1) g W
  have h₁ := total_ok Prod.fst g W
  have h₂ := total_ok Prod.snd g W
  have h₃ := total_ok (frame16 (g/560)).block g W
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
  have hval : value F P X ≤ (t.arm b + t.row s.1 * (u+1) + t.col s.2.1 * (v+1) + t.block s.2.2 * (v+1))*C := by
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
    have hm' : W z ≤ t.hit := topOn_ok (List.mem_toFinset.mp (by rw [Local25.cells_set];exact hz)) W
    have hx : 1 ≤ X z := by unfold X base;omega
    rw [jump,hw z hz,hw z hz,show X z+d-1=X z-1+d by omega,Nat.mul_add,Nat.mul_add,
      Nat.add_sub_cancel_left,Nat.mul_comm C,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm')
  rw [exactUpper,Nat.add_mul]
  exact Nat.add_le_add hval hg
end
end Later27
#print axioms Later27.detail_bound
