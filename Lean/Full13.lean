import Collision13
import Monotone13

/-! # The maximal depth table with finite residue and mark choices -/
namespace OddCoverMargin
open Finset OddCoverLive OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
variable {n : ℕ}

abbrev AllVectors (H : Height) := (j : Fin 9) → Fin (H j+1)
abbrev VectorSet (H : Height) := {v : AllVectors H // ∃ j, (v j).val ≠ 0}
def count (H : Height) := Fintype.card (VectorSet H)
def vector (H : Height) (k : Fin (count H)) := (Fintype.equivFin (VectorSet H)).symm k
def depths (H : Height) : Table (count H) := fun k j => ((vector H k).val j).val

theorem inj_depths (H : Height) : Function.Injective (depths H) := by
  intro i k e
  apply (Fintype.equivFin (VectorSet H)).symm.injective
  apply Subtype.ext
  funext j
  exact Fin.ext (congrFun e j)

theorem nonzero (H : Height) (k : Fin (count H)) : depths H k ≠ 0 := by
  obtain ⟨j,hj⟩ := (vector H k).property
  exact fun he => hj (congrFun he j)

theorem bounded (H : Height) (k : Fin (count H)) : small H (depths H) k :=
  fun j => Nat.le_of_lt_succ (((vector H k).val j).isLt)

theorem embedding (H : Height) (d : Table n) (hi : Function.Injective d)
    (hn : ∀ k, d k ≠ 0) (hs : ∀ k, small H d k) :
    ∃ f : Fin n → Fin (count H), Function.Injective f ∧ depths H ∘ f = d := by
  let v : Fin n → VectorSet H := fun i => ⟨fun j => ⟨d i j, Nat.lt_succ_of_le (hs i j)⟩,by
    by_contra! he
    exact hn i (funext fun j => he j)⟩
  let f := fun i => Fintype.equivFin (VectorSet H) (v i)
  have e : depths H ∘ f = d := by
    funext i j
    simp [f,depths,vector,v]
  refine ⟨f,fun i k h => hi ?_,e⟩
  exact (congrFun e i).symm.trans ((congrArg (depths H) h).trans (congrFun e k))

abbrev Positions (H : Height) :=
  Fin (count H) → Fin (3^H 0) × Fin (5^H 1)

def anchors (H : Height) (P : Positions H) : Table (count H) :=
  residue (depths H) (fun i j => if j = 0 then (P i).1.val else (P i).2.val)

theorem normalized (H : Height) (P : Positions H) :
    residue (depths H) (anchors H P) = anchors H P := by
  funext i j
  simp only [residue,anchors]
  split_ifs <;> simp

lemma small_residues {H : Height} {d t : Table n}
    (hs : ∀ i, small H d i) (ht : residue d t = t) (i : Fin n) :
    t i 0 < 3^H 0 ∧ t i 1 < 5^H 1 := by
  have h0 := congrFun (congrFun ht i) 0
  have h1 := congrFun (congrFun ht i) 1
  simp [residue] at h0 h1
  constructor
  · rw [← h0]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity : 0 < 3^d i 0))
      (Nat.pow_le_pow_right (by decide) (hs i 0))
  · rw [← h1]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity : 0 < 5^d i 1))
      (Nat.pow_le_pow_right (by decide) (hs i 1))

theorem pad_layout (H : Height) (d t : Table n) (hi : Function.Injective d)
    (hn : ∀ i, d i ≠ 0) (hs : ∀ i, small H d i) (ht : residue d t = t) :
    ∃ (P : Positions H) (f : Fin n → Fin (count H)), Function.Injective f ∧
      depths H ∘ f = d ∧ anchors H P ∘ f = t := by
  obtain ⟨f,hf,he⟩ := embedding H d hi hn hs
  have h := small_residues hs ht
  let R := fun i => ((⟨t i 0,(h i).1⟩ : Fin (3^H 0)),(⟨t i 1,(h i).2⟩ : Fin (5^H 1)))
  let P : Positions H := Function.extend f R (fun _ => (⟨0,by positivity⟩,⟨0,by positivity⟩))
  have hp (i) : P (f i) = R i := hf.extend_apply _ _ _
  refine ⟨P,f,hf,he,?_⟩
  apply Eq.trans _ ht
  funext i j
  have hv : depths H (f i) = d i := congrFun he i
  simp only [Function.comp_apply,anchors,residue,hp,hv,R]
  split_ifs <;> subst_vars <;> rfl

def best (d t : Table n) (z : Point) :=
  univ.sup' (Finset.univ_nonempty : (univ : Finset Choice).Nonempty) (margin d t z)

lemma best_iff (H : Height) (d t : Table n) (ε : ℝ) :
    testAt H d t ε ↔ size (H 0) (H 1) * ε < ∑ z ∈ box (H 0) (H 1), best d t z := by
  constructor
  · rintro ⟨C,hC⟩
    exact hC.trans_le (sum_le_sum fun z _ => le_sup' (margin d t z) (mem_univ (C z)))
  · intro h
    have hopt (z : Point) : ∃ c, best d t z = margin d t z c := by
      obtain ⟨c,hm,he⟩ := exists_max_image univ (margin d t z) univ_nonempty
      exact ⟨c,le_antisymm (sup'_le _ _ he) (le_sup' _ hm)⟩
    choose C hC using hopt
    exact ⟨C,h.trans_le (sum_le_sum fun z _ => (hC z).le)⟩

def score (H : Height) (P : Positions H) : ℝ :=
  ∑ z ∈ box (H 0) (H 1), best (depths H) (anchors H P) z

def FullTest (H : Height) (ε : ℝ) : Prop :=
  ∀ P : Positions H, size (H 0) (H 1) * ε < score H P

theorem full_iff {H : Height} {ε : ℝ} : FullTest H ε ↔ FiniteTest H ε := by
  constructor
  · intro test n _ d t hi hn hs ht
    obtain ⟨P,f,hf,hd,he⟩ := pad_layout H d t hi hn hs ht
    obtain ⟨C,hC⟩ := (best_iff H (depths H) (anchors H P) ε).mpr (test P)
    refine ⟨C,hC.trans_le (sum_le_sum fun z _ => ?_)⟩
    simpa only [hd,he] using margin_mono (depths H) (anchors H P) f hf z (C z)
  · intro test P
    exact (best_iff _ _ _ _).mp (test _ (bounded_count H _ (inj_depths H) (bounded H))
      _ _ (inj_depths H) (nonzero H) (bounded H) (normalized H P))

def Goal13 : Prop := FullTest fine (1 / 5000000000000)

theorem layouts_of_full (test : Goal13) : CoversLayouts OddCoverAudit.rows :=
  layouts_of_fine (full_iff.mp test)

theorem rank_ten_of_full (test : Goal13)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : OddCoverBridge.Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  OddCoverAudit.rank_ten_of_realization (layouts_of_full test) c

end
end OddCoverMargin
#print axioms OddCoverMargin.pad_layout
#print axioms OddCoverMargin.full_iff
#print axioms OddCoverMargin.layouts_of_full
#print axioms OddCoverMargin.rank_ten_of_full
#check OddCoverMargin.rank_ten_of_full
