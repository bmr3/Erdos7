import MaxWord21
import CheckOffer21

namespace OddCoverBatch21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverPacked OddCoverBits20
  OddCoverRows18 OddCoverRows19 OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
attribute [local irreducible] price tag offer result valid maps18 plain19

def charge (r : Profile15) (g u v : ℕ) :=
  let F := frame16 (g/560)
  weighted (leadingSite F (0,0,0)) 0 (vertexCode (0,0,0)) (terms g r) (1+u) (v+1)

def lane (r : Profile15) (u v : ℕ) := tag r + 39*(8*u+v)

lemma lane_lt {r : Profile15} {u v : ℕ} (hu : u < 11) (hv : v < 8) : lane r u v < size := by
  have ht := tag_lt r
  unfold size lane
  omega

theorem actual (r : Profile15) (g u v : ℕ) (hu : u < 11) (hv : v < 8)
    (b : Fin 2) (s : Places) (z : Grid) :
    let F := frame16 (g/560)
    let P := charge r g u v
    let x := base F b (1+u) (v+1) s
    let D := (1+u+1)*(v+1+1)
    let t := field g b s z
    OddCoverRows18.val F P x z = weight u * slot t.1 (lane r u v) ∧
    bonus F P x D z = weight u * slot t.2 (lane r u v) := by
  let F := frame16 (g/560)
  let e := if b = branch z.1 then 1 else 0
  let f := if s.1 = z.1 then 1 else 0
  let k := (if s.2.1 = z.2 then 1 else 0) + (if s.2.2 = F.block z then 1 else 0)
  let a := mass g z.1 z.2
  let n := 1+e+f*(u+2)+k*(v+2)
  let D := (u+2)*(v+2)
  have he : e ≤ 1 := by unfold e; split <;> decide
  have hf : f ≤ 1 := by unfold f; split <;> decide
  have hk : k ≤ 2 := by unfold k; split_ifs <;> decide
  have ha : a ∈ choices := (mass_cases g _ _).1
  have hn : n ≤ 32 := by
    have h1 := Nat.mul_le_mul hf (show u+2 ≤ 12 by omega)
    have h2 := Nat.mul_le_mul hk (show v+2 ≤ 9 by omega)
    unfold n
    omega
  have hd : D ≤ 108 := Nat.mul_le_mul (by omega : u+2 ≤ 12) (by omega : v+2 ≤ 9)
  have hx : base F b (1+u) (v+1) s z = n := by
    simp only [base,n,e,f,k,ite_mul,one_mul,zero_mul,add_mul]
    split_ifs <;> omega
  have ht : slot (field g b s z).1 (lane r u v) = slot (price a n) (tag r) ∧
      slot (field g b s z).2 (lane r u v) =
      slot (price a (n+D)) (tag r) - slot (price a n) (tag r) :=
    offer_ok e f k a u v he hf hk ha hu hv _ (tag_lt r)
  rw [price_eq r a ha n (by omega),price_eq r a ha (n+D) (by omega)] at ht
  have hc (m : ℕ) : cell F (charge r g u v) z m = weight u * curve r a m := by
    have hq := congrFun (scaled_eq g r (0,0,0) (1+u) (v+1) z.1 z.2) m
    have hh : factor F (0,0,0) (1+u) (v+1) z = weight u := by
      cases u <;> simp [weight,factor,topX,topY,Nat.add_comm 1]
    exact hq.trans (congrArg (fun l => l * curve r a m) hh)
  let x := base F b (1+u) (v+1) s
  change OddCoverRows18.val F (charge r g u v) x z = _ ∧ bonus F (charge r g u v) x _ z = _
  have hval : OddCoverRows18.val F (charge r g u v) x z = cell F (charge r g u v) z n := by
    rw [← hx]; rfl
  have hg : bonus F (charge r g u v) x ((1+u+1)*(v+1+1)) z =
      cell F (charge r g u v) z (n+D) - cell F (charge r g u v) z n := by
    rw [← hx,show 1+u+1 = u+2 by omega]
    unfold bonus onGrid jump cell
    split <;> simp [x,D]
  rw [hval,hg,hc,hc,ht.1,ht.2,Nat.mul_sub]
  exact ⟨rfl,rfl⟩

lemma dist_sup {α : Type} (l : Finset α) (w : ℕ) (f : α → ℕ) :
    w * l.sup f = l.sup (fun z => w * f z) := by
  induction l using Finset.induction_on with
  | empty => simp
  | @insert a l hn ih =>
    rw [sup_insert,sup_insert,← ih]
    rcases le_total (f a) (l.sup f) with h|h
    · rw [sup_eq_right.mpr h,sup_eq_right.mpr (Nat.mul_le_mul_left w h)]
    · rw [sup_eq_left.mpr h,sup_eq_left.mpr (Nat.mul_le_mul_left w h)]

lemma grid_bonus (F : Frame) (P : Price) (x : Array2) (D : ℕ) :
    gain F P x D = univ.sup (bonus F P x D) := by
  apply le_antisymm
  · refine Finset.sup_le fun z hz => ?_
    have h := Finset.le_sup (f:=bonus F P x D) (mem_univ z)
    simpa only [bonus,onGrid,if_pos hz] using h
  · exact Finset.sup_le fun z _ => bonus_le ..

theorem score_actual (r : Profile15) (g u v : ℕ) (hu : u < 11) (hv : v < 8)
    (b : Fin 2) (s : Places) :
    candidate (frame16 (g/560)) (charge r g u v) b (1+u) (v+1) s =
      weight u * slot (score g b s) (lane r u v) := by
  rw [(score_slots offer_small g b s _ (lane_lt hu hv)).2,Nat.left_distrib,
    Finset.mul_sum,dist_sup]
  simp only [candidate,total_grid,grid_bonus]
  refine congrArg₂ (· + ·) (sum_congr rfl (fun z _ => (actual r g u v hu hv b s z).1)) ?_
  exact congrArg (fun f : Grid → ℕ => univ.sup f) (funext fun z => (actual r g u v hu hv b s z).2)

end
end OddCoverBatch21
#print axioms OddCoverBatch21.score_actual
