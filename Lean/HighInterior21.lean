import HighInteriorData21
import MiddlePrefix21

/-! The central high tariff has a freely chosen mark. The two uniform
ceilings cover every mark. A lookup optionally sharpens the ceiling,
without any assumption on the marked locations that attain a peak. -/
namespace OddCoverPrefix21.High
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverAxes OddCoverSlots
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverVectors OddCoverDirect20
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000
set_option Elab.async false
attribute [local irreducible] vectorMiddle totals pairedMain18 entries

def fitsAll (t d : ℕ) :=
  (List.range 280).all fun i =>
    let a := read t (decodeQ16 i)
    decide (a%16 ≤ d ∧ a/16%16 ≤ 4 ∧ a/256 ≤ 8)

def height (s : ℕ) := if s = 0 then 10 else if s = 1 then 10 else
  if s = 2 then 9 else if s = 3 then 9 else if s = 4 then 9 else 10

theorem small (s : ℕ) : fitsAll (grid s) (height s) = true := by
  unfold grid height
  split_ifs <;> decide +kernel

lemma slopes (s : ℕ) (q : Quad) :
    read (grid s) q % 16 ≤ height s ∧ read (grid s) q / 16 % 16 ≤ 4 ∧
    read (grid s) q / 256 ≤ 8 := by
  have hh := List.all_eq_true.mp (small s) (quadCode q).val
    (List.mem_range.mpr (quadCode q).isLt)
  simpa only [quad_decode16,decide_eq_true_eq] using hh

lemma constant_bound (s : ℕ) (q : Quad) (x y z : Bool) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    plane (grid s) q x y z u v ≤ height s + u*4 + v*8 + (u+1)*(v+1) := by
  have he (i j : ℕ) : filter3 (lin (grid s) q.1 i j) x y z q.2 ≤ height s + i*4 + j*8 := by
    refine filter3_le.mpr fun r _ _ _ => ?_
    obtain ⟨h₁,h₂,h₃⟩ := slopes s (q.1,r)
    exact Nat.add_le_add (Nat.add_le_add h₁ (Nat.mul_le_mul_left i h₂)) (Nat.mul_le_mul_left j h₃)
  have hx : filter3 (fun r => read (grid s) (q.1,r)/16%16) x y z q.2 ≤ 4 :=
    filter3_le.mpr fun r _ _ _ => (slopes s (q.1,r)).2.1
  have hy : filter3 (fun r => read (grid s) (q.1,r)/256) x y z q.2 ≤ 8 :=
    filter3_le.mpr fun r _ _ _ => (slopes s (q.1,r)).2.2
  have hx' := Nat.mul_le_mul_left (u-2) hx
  have hy' := Nat.mul_le_mul_left (v-2) hy
  have h₁ := he 1 1
  have h₂ := he 1 2
  have h₃ := he 2 1
  have h₄ := he 2 2
  unfold plane
  dsimp only
  split_ifs <;> omega

lemma uniform {f : Bool → ℕ} {m : ℕ} (n : ℕ) (h : ∀ b, f b ≤ m) :
    joinN n f ≤ (n+1)*m := by
  rw [joinN,Nat.succ_mul,Nat.add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _)) (h _)

def universal (d : ℕ) :=
  sumN (fun i => sumN (fun j =>
    let e := (i+2)*((j+2)*(j+2))
    let b := d + (i+1)*4 + (j+1)*8 + (i+2)*(j+2)
    up (8*36032716*(e*b)) ((i+2)*((j+2)*((j+2)*(3^(i+2)*5^(j+2)))))) 8) 11

theorem limits : universal 9 = 73564786 ∧ universal 10 = 75966947 := by decide +kernel

lemma cost_limit (s : ℕ) (q : Quad) :
    cost (grid s) q 36032716 ≤ universal (height s) := by
  simp only [cost,universal,sumN_eq]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [up]
  refine Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ ?_) _) _)
  rw [Nat.mul_assoc (i+2),Nat.mul_assoc (j+2)]
  exact uniform _ fun x => uniform _ fun y => uniform _ fun z =>
    constant_bound s q x y z (by omega) (by omega)

def lookup (s : ℕ) (q : Quad) :=
  entries.find? fun p => p.1 == s*280 + (quadCode q).val

def ceiling (s : ℕ) (q : Quad) :=
  match lookup s q with
  | none => universal (height s)
  | some p => p.2

theorem ceiling_bound (s : ℕ) (q : Quad) :
    cost (grid s) q 36032716 ≤ ceiling s q := by
  rw [ceiling]
  cases h : lookup s q with
  | none => exact cost_limit s q
  | some p =>
    unfold lookup at h
    have hm : p ∈ entries := List.mem_of_find?_eq_some h
    have hk' := List.find?_some h
    have hk : p.1 = s*280 + (quadCode q).val := beq_iff_eq.mp hk'
    have hl := (quadCode q).isLt
    have he := List.all_eq_true.mp entries_ok p hm
    rw [checkHigh,beq_iff_eq,show p.1/280 = s by omega,
      show p.1%280 = (quadCode q).val by omega,quad_decode16] at he
    exact he.le

abbrev upperPrice (a : Entry) := firstPrice true (knobs a)

theorem high_tail (a : Entry) (q : Quad) :
    (split (site a) (upperPrice a) q).tail ≤ ceiling (a.info.key/39200) q := by
  have hp (z : Grid) (hz : z ∈ (shapeOf a).active) (n : ℕ) :
      upperPrice a z n = 36032716*(n-2) := by
    have h := first_center17 true z n
    simp only [upperPrice,knobs,source,firstPrice,firstHinges,Hinges.cost,center a z hz] at h ⊢
    exact h
  exact (tail_bound (geometry _) hp _ _).trans (ceiling_bound _ _)

def highBill (a : Entry) (p : Cube) :=
  univ.sup fun q : Quad =>
    min (edge (site a) (upperPrice a) q p + ceiling (a.info.key/39200) q)
      (secondSum (site a) 0 12 9 (vertexCode p) (upperPrice a) q)

theorem high_bound (a : Entry) (p : Cube) :
    peakN (site a) 0 12 9 (vertexCode p) (upperPrice a) ≤ highBill a p := by
  refine Finset.sup_le fun q hq => le_trans ?_ (Finset.le_sup
    (s:=univ) (f:=fun j : Quad =>
      min (edge (site a) (upperPrice a) j p + ceiling (a.info.key/39200) j)
        (secondSum (site a) 0 12 9 (vertexCode p) (upperPrice a) j)) hq)
  rw [OddCoverInteger.cap,first_eq]
  exact min_le_min (Nat.add_le_add_left (high_tail a q) _) le_rfl

def both (a : Entry) (p : Cube) :=
  let P := knobs a
  let q := markOf a
  let A := priceTable (directRule18 (shapeOf a) q) P rates16
  let M := massTable rates16 (used (shapeOf a) P)
  let k := vertexCode p
  min (edge (site a) (tariff a) q p + credit a)
      (secondSum (site a) 0 12 9 k A.low q) + highBill a p +
    (∑ r, peakN (site a) 0 12 9 k (A.rest r)) + tailBill (shapeOf a).active.card 12 9 M

theorem both_bound (a : Entry) (p : Cube) : middleBill a p ≤ both a p :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (high_bound a p)) le_rfl) le_rfl

def Both21 : Prop :=
  ∀ a ∈ vectorMiddle, ∀ i ∈ keep a (source a), ∀ v : VertY,
    both a (i,v) ≤ OddCoverDirect20.classCap a (source a) i v

theorem sufficient (h : Both21) : Middle21 :=
  fun a ha i hi v => (both_bound a (i,v)).trans (h a ha i hi v)

end
end OddCoverPrefix21.High
#print axioms OddCoverPrefix21.High.high_bound
#print axioms OddCoverPrefix21.High.sufficient
