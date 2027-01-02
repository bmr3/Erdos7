import Boundary25
import Pay25

/-! Exact order of the 13 and 4 words in the packed comparisons.
The split case has 12 individual terms followed by the sum over v>0.
The joint case uses 2*(u>0)+(v>0), with a fixed mark in every word. -/
namespace OddCoverReplay25
open OddCoverReplay24 OddCoverSymmetry25 OddCoverShape OddCoverGroups
open OddCoverRows18 OddCoverInteger Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price OddCoverSum21.select frame16

def piece (xs : List ℕ) (j k : ℕ) := digit (clean ((xs[k]?).getD 0)) j

lemma bill_range (xs : List ℕ) (j : ℕ) :
    bill xs j = ∑ k ∈ range xs.length, piece xs j k := by
  induction xs with
  | nil => simp only [bill, List.map_nil, List.sum_nil, List.length_nil, range_zero, sum_empty]
  | cons x xs ih =>
    rw [List.length_cons, sum_range_succ' (piece (x::xs) j), Nat.add_comm _ (piece (x::xs) j 0)]
    exact congrArg (fun d => digit (clean x) j + d) ih

lemma four_terms (f : ℕ → ℕ) :
    (∑ k ∈ range 4, f k) = f 0 + f 1 + f 2 + f 3 := by
  rw [sum_range_succ f 3, sum_range_succ f 2, sum_range_succ f 1,
    sum_range_succ f 0, range_zero, sum_empty, Nat.zero_add]

lemma thirteen_terms (f : ℕ → ℕ) :
    (∑ k ∈ range 13, f k) = f 0 + columnSum f + f 12 := by
  unfold columnSum
  rw [sum_range_succ f 12, sum_range_succ' f 11, Nat.add_comm _ (f 0)]

lemma single_le_bill (xs : List ℕ) (j : ℕ) (h : xs.length = 13)
    (e : ℕ → ℕ) (r : ℕ) (h₁ : ∀ u < 12, e u ≤ piece xs j u)
    (h₂ : r ≤ piece xs j 12) : e 0 + columnSum e + r ≤ bill xs j := by
  rw [bill_range, h, thirteen_terms]
  refine Nat.add_le_add (Nat.add_le_add (h₁ 0 (by decide)) ?_) h₂
  unfold columnSum
  exact Finset.sum_le_sum fun u hu => h₁ (u+1) (Nat.succ_lt_succ (mem_range.mp hu))

lemma joint_le_bill (xs : List ℕ) (j : ℕ) (h : xs.length = 4)
    {a b c d : ℕ} (ha : a ≤ piece xs j 0) (hb : b ≤ piece xs j 1)
    (hc : c ≤ piece xs j 2) (hd : d ≤ piece xs j 3) : a+b+c+d ≤ bill xs j := by
  rw [bill_range, h, four_terms]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc) hd

lemma at_plane {t : ℕ} {i : Fin 39} (hi : plane t = i.val) (g j : ℕ) :
    primary t g j = rate g (lane i) (decodeV16 j) := by
  have h : curve t = lane i := by
    funext a n
    simp only [curve, lane, hi]
  exact congrArg (fun C => rate g C (decodeV16 j)) h

def SplitPieces (e : Entry) (j : ℕ) (b : Fin 2) : Prop :=
  ∃ i : Fin 39, plane e.tag = i.val ∧
    let p := decodeV16 j
    let f := freeAt e.g (rate e.g (lane i) p) b
    (∀ u < 12, singleEdge e.g p i b u ≤ piece e.amounts j u) ∧
    rowSum f + insideSum f ≤ piece e.amounts j 12

def JointPieces (e : Entry) (q : Quad) : Prop :=
  ∃ i : Fin 39, plane e.tag = i.val ∧
    let p := decodeV16 e.key
    let f := commonAt e.g (rate e.g (lane i) p) q
    let a := jointEdge e.g p i q
    let z := piece e.amounts (quadIndex q)
    a 0 ≤ z 0 ∧ rowSum f ≤ z 1 ∧ columnSum a ≤ z 2 ∧ insideSum f ≤ z 3

theorem split_piece_bound {e : Entry} {j : ℕ} {b : Fin 2}
    (h : Valid false e) (hp : SplitPieces e j b) :
    branchBill e.g (primary e.tag e.g j) b ≤ bill e.amounts j := by
  obtain ⟨i,hi,h₁,h₂⟩ := hp
  rw [at_plane hi, independent_parts]
  exact single_le_bill _ _ h.1 (singleEdge e.g (decodeV16 j) i b) _ h₁ h₂

theorem joint_piece_bound {e : Entry} {q : Quad}
    (h : Valid true e) (hp : JointPieces e q) :
    markedBill e.g (primary e.tag e.g e.key) q ≤ bill e.amounts (quadIndex q) := by
  obtain ⟨i,hi,h₁,h₂,h₃,h₄⟩ := hp
  rw [at_plane hi, common_parts]
  exact joint_le_bill _ _ h.1 h₁ h₂ h₃ h₄

def LocalPieces (I C : TableOfEntries) : Prop :=
  (∀ xs ∈ I, ∀ e ∈ xs, ∀ j < 140, digit e.aux j = 0 →
    ∀ b : Fin 2, e.key = b.val → SplitPieces e j b) ∧
  (∀ xs ∈ C, ∀ e ∈ xs, ∀ q : Quad, JointPieces e q)

theorem origins_from_pieces {I C : TableOfEntries} (hi : Certified I false)
    (hc : Certified C true) (hp : LocalPieces I C) : Origins I C :=
  ⟨fun xs hx e he j hj hz b hb => split_piece_bound (hi xs hx e he)
      (hp.1 xs hx e he j hj hz b hb),
    fun xs hx e he q => joint_piece_bound (hc xs hx e he) (hp.2 xs hx e he q)⟩

theorem initial_from_pieces {I C : TableOfEntries} (hex : Exhaustive I)
    (hi : Certified I false) (hc : Certified C true) (ha : AllGeometric I C)
    (hp : LocalPieces I C) : InitialBills :=
  by_origins hex hi ha (origins_from_pieces hi hc hp)
end
end OddCoverReplay25
#print axioms OddCoverReplay25.split_piece_bound
#print axioms OddCoverReplay25.joint_piece_bound
#print axioms OddCoverReplay25.initial_from_pieces
