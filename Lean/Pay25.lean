import Domain25
import OrbitRoutes25
import Refined25
import PackedTransport25

/-! The arithmetic, branch coverage and orbit obligations are separate from
the local geometric upper bounds. In particular transporting only the branch
would not suffice in the joint case: transport the whole fixed mark. -/
namespace OddCoverReplay25
open OddCoverReplay24 OddCoverSymmetry25 OddCoverShape OddCoverGroups
open OddCoverRows18 OddCoverInteger Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] OddCoverBatch21.price OddCoverSum21.select

def plane (t : ℕ) := (OddCoverSum21.tags.map Prod.fst).idxOf t
def curve (t a n : ℕ) := OddCoverBatch21.slot (OddCoverBatch21.price a n) (plane t)
def primary (t g j : ℕ) := rate g (curve t) (decodeV16 j)
def quadIndex (q : Quad) := 140*q.1.val + 28*q.2.1.val + 7*q.2.2.1.val + q.2.2.2.val

theorem quadIndex_lt (q : Quad) : quadIndex q < 280 := by unfold quadIndex; omega
theorem decode_index (q : Quad) : decodeQ16 (quadIndex q) = q := by
  obtain ⟨b,r,c,d⟩ := q
  simp only [decodeQ16,decodeV16,quadIndex,Prod.mk.injEq,Fin.ext_iff]
  omega

def Certified (I : TableOfEntries) (c : Bool) :=
  ∀ xs ∈ I, ∀ e ∈ xs, Valid c e
def Origins (I C : TableOfEntries) : Prop :=
  (∀ xs ∈ I, ∀ e ∈ xs, ∀ j < 140, digit e.aux j = 0 → ∀ b : Fin 2, e.key = b.val →
    branchBill e.g (primary e.tag e.g j) b ≤ bill e.amounts j) ∧
  (∀ xs ∈ C, ∀ y ∈ xs, ∀ q : Quad,
    markedBill y.g (primary y.tag y.g y.key) q ≤ bill y.amounts (quadIndex q))

def AllGeometric (I C : TableOfEntries) : Prop :=
  ∀ xs ∈ I, ∀ e ∈ xs, ∀ j < 140, digit e.aux j ≠ 0 →
    ∃ ys ∈ C, ∃ y ∈ ys, e.tag = y.tag ∧ e.g = y.g ∧
      (∀ D : ℕ → Curve, common e.g D (decodeV16 j) = common y.g D (decodeV16 y.key)) ∧
      (∀ D : ℕ → Curve, independent e.g D (decodeV16 j) = independent y.g D (decodeV16 y.key)) ∧
      (∀ k < 280, bill y.amounts k ≤ allowance e.tag e.g j)

theorem transport_all {I C : TableOfEntries} (hc : Certified C true)
    (hl : ∀ xs ∈ I, GeometricBlock C xs) : AllGeometric I C := by
  intro xs hx e he j _ hj
  obtain ⟨ys,hy,y,hy',ht,hg,hcost,T,htarget⟩ := hl xs hx e he j hj
  have hv : y.aux < 140 ∧ ∀ k < 280, bill y.amounts k ≤ allowance y.tag y.g y.aux :=
    (hc ys hy y hy').2
  refine ⟨ys,hy,y,hy',ht,hg,?_,?_,fun k hk => (hv.2 k hk).trans hcost⟩
  · intro D
    rw [T.common_eq D,htarget,hg]
  · intro D
    rw [T.independent_eq D,htarget,hg]

def InitialBills : Prop :=
  ∀ t g, required t g → ∀ j < 140, common g (curve t) (decodeV16 j) ≤ allowance t g j

theorem by_origins {I C : TableOfEntries} (hex : Exhaustive I)
    (hs : Certified I false) (ha : AllGeometric I C) (ho : Origins I C) :
    InitialBills := by
  intro t g ht j hj
  apply Finset.sup_le
  intro q _
  obtain ⟨xs,hx,e,he,eq⟩ := hex t g ht q.1.val q.1.isLt
  simp only [stamp,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,hb⟩ := eq
  by_cases hz : digit e.aux j = 0
  · exact (marked_le_branch _ _ q).trans ((ho.1 xs hx e he j hj hz q.1 hb).trans
      ((hs xs hx e he).2 j hj hz))
  obtain ⟨ys,hy,y,hy',ht',_,hm,_,hk⟩ := ha xs hx e he j hj hz
  have h := hm (curve e.tag)
  apply le_trans (Finset.le_sup (f := markedBill e.g (primary e.tag e.g j)) (Finset.mem_univ q))
  rw [show univ.sup (markedBill e.g (primary e.tag e.g j)) =
    common y.g (curve e.tag) (decodeV16 y.key) from h]
  apply Finset.sup_le
  intro u _
  have hh := ho.2 ys hy y hy' u
  rw [← ht'] at hh
  exact hh.trans (hk _ (quadIndex_lt u))
end
end OddCoverReplay25
#print axioms OddCoverReplay25.transport_all
#print axioms OddCoverReplay25.by_origins
