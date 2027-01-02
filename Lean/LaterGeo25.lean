import Pay25
import PriceRoute25

/-! The three families use a common low mark, separate peak marks on 39
continuations, a constant tail and a high peak with a possible rebate.
All tables here are already weighted. The pointwise comparisons against
the supplied 41 components and high charges are explicit hypotheses. -/
namespace OddCoverLater25
open OddCoverTotals25 OddCoverVectors OddCoverPacked OddCoverShape OddCoverGroups
open OddCoverSymmetry25 OddCoverReplay25 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 40000
set_option Elab.async false
attribute [local irreducible] bestBill worst covers invoice high

def rates (g : ℕ) (P : Table) (k : ℕ) := bestBill g P (decodeQ16 k)
def peak (g : ℕ) (P : Table) := univ.sup (bestBill g P)

theorem worst_rates (g : ℕ) (P : Table) : worst (rates g P) = peak g P := by
  apply Nat.le_antisymm
  · apply (worst_le _ _).mpr
    exact fun k _ => Finset.le_sup (f := bestBill g P) (mem_univ (decodeQ16 k))
  · apply Finset.sup_le
    intro q _
    have h := le_worst (rates g P) (quadIndex_lt q)
    rwa [rates,decode_index] at h

theorem worst_const (n : ℕ) : worst (fun _ => n) = n :=
  Nat.le_antisymm ((worst_le _ _).mpr fun _ _ => Nat.le_refl _) (le_worst (fun _ => n) (by decide : 0 < 280))

structure Geometry where
  low : Table
  mid : Fin 39 → Table
  highT : Table
  tail : ℕ

def form (secondary : Bool) (a : Entry) :=
  560 * (if secondary then 2 else a.info.key / 39200)
def lowMark (secondary : Bool) (a : Entry) :=
  if secondary then a.info.key / (280*281*18*18) else a.info.key / 140 % 280

variable (g j : ℕ) (G : Geometry)

def parts :=
  (fun _ : ℕ => rates g G.low j) ::
    ((List.finRange 39).map (fun i => rates g (G.mid i)) ++ [fun _ : ℕ => G.tail])
def commonPart := rates g G.low j +
    ((List.finRange 39).map fun i => peak g (G.mid i)).sum + G.tail

lemma assemble (L : List (Fin 39)) (a b : ℕ)
    (f : Fin 39 → OddCoverTotals25.Price) (z : Fin 39 → ℕ)
    (h : ∀ i, worst (f i) = z i) :
    (((fun _ : ℕ => a) :: (L.map f ++ [fun _ : ℕ => b])).map worst).sum =
      a + (L.map z).sum + b := by
  have hm : (L.map f).map worst = L.map z := by
    rw [List.map_map, show worst ∘ f = z from funext h]
  rw [List.map_cons,List.map_append,hm,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,
      worst_const a,worst_const b,Nat.add_assoc]

theorem parts_eq : ((parts g j G).map worst).sum = commonPart g j G :=
  assemble (List.finRange 39) (rates g G.low j) G.tail
    (fun i => rates g (G.mid i)) (fun i => peak g (G.mid i))
    (fun i => worst_rates g (G.mid i))

attribute [local irreducible] parts commonPart rates peak

def localFits (r : Certificate) (v : ℕ) :=
  covers v (parts g j G) r.parts ∧ peak g G.highT ≤ high r v

def directResult (xs : List Certificate) (ys : List Entry) : Prop :=
  ∀ a ∈ ys, ∃ r ∈ xs, r.key = a.info.key ∧ ∀ v < 140, ∀ F : Geometry,
    localFits (form false a) (lowMark false a) F r v →
    commonPart (form false a) (lowMark false a) F + peak (form false a) F.highT ≤
      slot (cost a.packed) v

theorem direct_geo {xs : List Certificate} {ys : List Entry} (h : RouteDirect xs ys) :
    directResult xs ys := by
  intro a ha
  obtain ⟨r,hr,hk,_,hb⟩ := h a ha
  refine ⟨r,hr,hk,?_⟩
  intro v hv F hf
  rw [← parts_eq,← worst_rates]
  exact hb v hv _ (rates (form false a) F.highT) hf.1
    ((worst_le _ _).mp ((worst_rates (form false a) F.highT).le.trans hf.2))

def withMark (sel : Option (Fin 280)) :=
  let m := peak g G.highT
  let y := match sel with
  | none => m
  | some k => rates g G.highT k.val
  commonPart g j G + m - 6*(m-y)/7

theorem withMark_eq (sel : Option (Fin 280)) :
    withMark g j G sel = invoice (parts g j G) (rates g G.highT) sel := by
  cases sel <;> simp only [withMark,invoice,parts_eq,worst_rates]

theorem middle : directResult rowsMiddle vectorMiddle := direct_geo actualMiddle

theorem secondary :
    ∀ a ∈ vectorLeaf, ∃ r ∈ rowsLeaf, ∃ p ∈ r.columns,
      r.key / 280 = a.info.key / 280 ∧ r.columns[a.info.key % 280]? = some p ∧
      p.1 = a.packed ∧ ∀ v < 140, ∀ F : Geometry,
      localFits (form true a) (lowMark true a) F r v →
      (suppressed r = false →
        rates (form true a) F.highT (markId r (a.info.key % 280)) ≤ charge r p v) →
      withMark (form true a) (lowMark true a) F (selectedMark r (a.info.key % 280)) ≤
        slot (cost a.packed) v := by
  intro a ha
  obtain ⟨r,hr,p,hp,hk,hi,hv,_,_,_,h⟩ := actualLeaf a ha
  refine ⟨r,hr,p,hp,hk,hi,hv,?_⟩
  intro v hb F hf hy
  rw [withMark_eq]
  exact h v hb _ (rates (form true a) F.highT) hf.1
    ((worst_le _ _).mp ((worst_rates (form true a) F.highT).le.trans hf.2)) hy
end
end OddCoverLater25
#print axioms OddCoverLater25.middle
#print axioms OddCoverLater25.secondary
