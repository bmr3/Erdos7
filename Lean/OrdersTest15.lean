import Order15

/-!
# Per-label upper bounds on the unrounded vertex price

A box specifies allowed low residues label by label. A certificate for one
vertex uses a distribution on orders in each active cell, and an upper bound
per label. The latter is tested separately against each possible placement.
For a fixed placement the fee is summed over all of its cells, with the same
placement used in all layers.

The final reduction leaves just the branch, row, column and block residues
as joint parameters. Every singleton and every later label may be placed
independently. Existence of enough numerical certificates remains open.
-/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverMargin
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

variable {n : ℕ} {F : Frame}

abbrev LowPair := Fin 9 × Fin 5
abbrev LowBox (n : ℕ) := Fin n → Set LowPair

def touches (d : Table n) (F : Frame) (z : Grid) (i : Fin n) (b : LowPair) :=
  F.row z.1 ≡ b.1.val [MOD 3^(min 2 (d i 0))] ∧
  F.col z.2 ≡ b.2.val [MOD 5^(min 1 (d i 1))]

def incident (d : Table n) (F : Frame) (z : Grid) (P : LowPositions n) :=
  univ.filter (fun i => touches d F z i (P i))

theorem Site.vertex_potential (S : Site F) (a b : ℕ) (d : Table n) (P : LowPositions n)
    (s : ℕ) (W : Rule) (k : Fin 140) :
    S.vertex a b d P s W k =
      ∑ z ∈ F.active, S.potential a b d s W k z (incident d F z P) := by
  have h (z : Grid) (u v : ℕ) :
      activeInput d u v (incident d F z P) = layerMask d P F z u v := by
    funext i
    simp only [activeInput,incident,mem_filter,mem_univ,true_and,touches,layerMask]
  simp only [Site.vertex,Site.potential,h]

def Site.quoted (S : Site F) (a b : ℕ) (d : Table n) (B : LowBox n)
    (s : ℕ) (W : Rule) (k : Fin 140) (budget : ℝ) : Prop :=
  let f := S.potential a b d s W k
  ∃ (M : Grid → OrderMix n) (cap : Fin n → ℝ),
    (∀ i, ∀ p ∈ B i, (∑ z ∈ F.active,
      if touches d F z i p then (M z).fee (f z) i else 0) ≤ cap i) ∧
    (∑ z ∈ F.active, f z ∅) + ∑ i, cap i ≤ budget

theorem Site.vertex_le_quote (S : Site F) {a b : ℕ} {d : Table n} {B : LowBox n}
    {s : ℕ} {W : Rule} {k : Fin 140} {budget : ℝ}
    (h : S.quoted a b d B s W k budget) {P : LowPositions n} (hP : ∀ i, P i ∈ B i) :
    S.vertex a b d P s W k ≤ budget := by
  obtain ⟨M,cap,hcap,hcost⟩ := h
  rw [S.vertex_potential]
  refine le_trans ?_ hcost
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  refine le_trans (sum_le_sum fun z _ => (S.potential_inc a b d s W k z).mixed
    (M z) (incident d F z P)) ?_
  simp only [incident,sum_filter]
  rw [sum_comm]
  exact sum_le_sum fun i _ => hcap i (P i) (hP i)

def primarySet (d : Table n) :=
  univ.filter fun i => d i 0 + d i 1 ≤ 2 ∧ d i 1 ≤ 1

def primaryBox (d : Table n) (p : ↥(primarySet d) → LowPair) : LowBox n :=
  fun i => {b | ∀ h : i ∈ primarySet d, b = p ⟨i,h⟩}

def Site.paidBox (S : Site F) (a b : ℕ) (d : Table n) (B : LowBox n) : Prop :=
  ∃ (s : ℕ) (W : Rule), ∀ i c j, 20/3 ≤ S.funds s W i (c,j) ∧
    S.quoted a b d B s W (vertexCode (i,c,j)) ((49999999/50000000) * S.funds s W i (c,j))

lemma Site.good_of_paidBox (S : Site F) {a b : ℕ} {d : Table n} {B : LowBox n}
    (h : S.paidBox a b d B) {P : LowPositions n} (hP : ∀ i, P i ∈ B i) :
    ∃ (s : ℕ) (W : Rule), S.good a b d P s W := by
  obtain ⟨s,W,h⟩ := h
  exact ⟨s,W,fun i c j => ⟨(h i c j).1,
    sub_nonneg.mpr (S.vertex_le_quote (h i c j).2 hP)⟩⟩

def OrdersTest15 : Prop :=
  ∀ (F : Frame) (S : Site F) (p : ↥(primarySet (depths compact14)) → LowPair),
    S.paidBox 18 12 (depths compact14) (primaryBox (depths compact14) p)

theorem direct_of_fees (h : OrdersTest15) : Direct14 := by
  intro F S P
  exact S.good_of_paidBox (h F S (fun i => P i.val)) (P:=P) (fun _ _ => rfl)

theorem goal_of_fees (h : OrdersTest15) : Goal13 :=
  goal_of_direct (direct_of_fees h)

theorem layouts_of_fees (h : OrdersTest15) : CoversLayouts OddCoverAudit.rows :=
  layouts_of_full (goal_of_fees h)

theorem rank_ten_of_fees (h : OrdersTest15) {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_direct (direct_of_fees h) c

end
end OddCoverShape
#print axioms OddCoverShape.Site.vertex_le_quote
#print axioms OddCoverShape.direct_of_fees
#print axioms OddCoverShape.goal_of_fees
#print axioms OddCoverShape.layouts_of_fees
#print axioms OddCoverShape.rank_ten_of_fees
#check OddCoverShape.rank_ten_of_fees
