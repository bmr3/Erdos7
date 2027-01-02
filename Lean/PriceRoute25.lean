import Majorize25
import LinkMiddle25
import LinkLeaf25

/-! Connect the direct and secondary debit formulas to the actual vector
words. The secondary mark is determined by the source key and arity. -/
namespace OddCoverTotals25
open OddCoverPacked OddCoverVectors
set_option maxRecDepth 42000
set_option maxHeartbeats 30000000
set_option Elab.async false

def unmarked (r : Certificate) : Bool :=
  (r.columns.length == 1) && r.columns.all fun p => p.2.isNone

def RouteDirect (xs : List Certificate) (ys : List Entry) : Prop :=
  ∀ a ∈ ys, ∃ r ∈ xs, r.key = a.info.key ∧ r.parts.length = 41 ∧
    ∀ v < 140, ∀ (fs : List Price) (g : Price),
      covers v fs r.parts → (∀ k < 280, g k ≤ high r v) →
      (fs.map worst).sum + worst g ≤ slot (cost a.packed) v

theorem direct {xs : List Certificate} {ys : List Entry} (h : Indexed xs ys)
    (he : xs.all unmarked = true) : RouteDirect xs ys := by
  intro a ha
  obtain ⟨r,hr,hpaid,p,hp,k,hk,hkey,hz⟩ := h a ha
  have hb := List.all_eq_true.mp he r hr
  simp only [unmarked,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hb
  have hu : p.2 = none := Option.isNone_iff_eq_none.mp (hb.2 p hp)
  have hi := List.getElem?_eq_some_iff.mp hk
  have hx : k = 0 := by have := hi.choose; omega
  rw [hx,Nat.add_zero] at hkey
  refine ⟨r,hr,hkey,hpaid.1,?_⟩
  intro v hv fs g hf hg
  have fi : Fits r p v fs g none := ⟨hf,hg,hu⟩
  have b := invoice_bound hpaid hp hv fi
  simpa only [invoice,Nat.sub_self,Nat.mul_zero,Nat.zero_div,Nat.sub_zero,limit,hz] using b

theorem actualMiddle : RouteDirect rowsMiddle vectorMiddle :=
  direct bridgeMiddle (by decide +kernel)

def fixMark (r : Certificate) : Nat := r.key / 280 % 281
def suppressed (r : Certificate) : Bool := (r.columns.length == 1) && (fixMark r == 280)
def layout (r : Certificate) : Bool :=
  (r.key % 280 == 0) &&
  (r.columns.length == 1 || ((r.columns.length == 280) && (fixMark r == 280))) &&
  r.columns.all (fun p => p.2.isNone == suppressed r)

theorem actualLayout : rowsLeaf.all layout = true := by decide +kernel

def markId (r : Certificate) (k : Nat) :=
  if r.columns.length = 1 then fixMark r else k

def selectedMark (r : Certificate) (k : Nat) : Option (Fin 280) :=
  if suppressed r then none else some ⟨markId r k % 280,Nat.mod_lt _ (by decide)⟩

/-- Every original entry, including each of the discarded columns,
is addressed by its unshifted group key and its own marked index.
A hidden mark contributes no rebate. -/
theorem actualLeaf :
    ∀ a ∈ vectorLeaf, ∃ r ∈ rowsLeaf, ∃ p ∈ r.columns,
       r.key / 280 = a.info.key / 280 ∧
       r.columns[a.info.key % 280]? = some p ∧ p.1 = a.packed ∧
       r.parts.length = 41 ∧
       (p.2.isNone = suppressed r) ∧
       (suppressed r = false → markId r (a.info.key % 280) < 280) ∧
       ∀ v < 140, ∀ (fs : List Price) (g : Price),
         covers v fs r.parts → (∀ k < 280, g k ≤ high r v) →
         (suppressed r = false → g (markId r (a.info.key % 280)) ≤ charge r p v) →
         invoice fs g (selectedMark r (a.info.key % 280)) ≤ slot (cost a.packed) v := by
  intro a ha
  obtain ⟨r,hr,hpaid,p,hp,k,hk,hkey,hz⟩ := bridgeLeaf a ha
  have hb := List.all_eq_true.mp actualLayout r hr
  simp only [layout,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at hb
  have hcol : k < r.columns.length := (List.getElem?_eq_some_iff.mp hk).choose
  have hlen : k < 280 := by omega
  have he : k = a.info.key % 280 := by omega
  subst k
  have hmark (hs : suppressed r = false) : markId r (a.info.key % 280) < 280 := by
    unfold markId
    split
    · next h =>
      have hne : fixMark r ≠ 280 := by intro hh; simp [suppressed,h,hh] at hs
      have hfix : fixMark r < 281 := Nat.mod_lt _ (by decide)
      omega
    · exact hlen
  refine ⟨r,hr,p,hp,by omega,hk,hz,hpaid.1,hb.2 p hp,hmark,?_⟩
  intro v hv fs g hf hg hm
  have fi : Fits r p v fs g (selectedMark r (a.info.key % 280)) := by
    refine ⟨hf,hg,?_⟩
    cases hs : suppressed r with
    | true =>
      have hx := hb.2 p hp
      rw [hs] at hx
      simpa only [selectedMark,hs,if_true] using Option.isNone_iff_eq_none.mp hx
    | false =>
      simp only [selectedMark,hs,Bool.false_eq_true,if_false,Nat.mod_eq_of_lt (hmark hs)]
      exact hm hs
  have b := invoice_bound hpaid hp hv fi
  simpa only [limit,hz] using b

end OddCoverTotals25
#print axioms OddCoverTotals25.actualMiddle
#print axioms OddCoverTotals25.actualLeaf
