import Read17
import LeafCover16

/-! Match each record to its original reserve word and to every applicable
column, including the columns that are not selected by the final cover. -/
namespace OddCoverVectors
open OddCoverSecondary
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def leafField (r : Record) (p : Nat) : Field :=
  ⟨(((r.j*18+r.h)*18+r.l)*281+r.i)*280+p, r.minimum, r.ratio p⟩

def attachedRows := projectionRows.zip OddCoverWords.ProjectionRows12.data ++
                    terminalRows.zip OddCoverWords.TerminalRows12.data

def leafColumns (x : Record × Nat) :=
  let f := loadFunds 140 x.2
  (List.range x.1.arity).map fun p => (leafField x.1 p,f)

def leafStamp (a : Entry) := (a.info,funds a.packed)

theorem leaf_funds : vectorLeaf.map leafStamp = attachedRows.flatMap leafColumns := by
  decide +kernel

attribute [local irreducible] vectorLeaf attachedRows

theorem leaf_attained {r : Record} {e : OddCoverReserve.Entry} {w : ℕ} (h : Attached r e w)
    (p : ℕ) (hp : p < r.arity) :
    ∃ a ∈ vectorLeaf, a.info = leafField r p ∧ Attained a ∧
      ∀ i : Fin 140, OddCoverPacked.slot (funds a.packed) i.val =
        OddCoverWords.funds (OddCoverWords.readAt i.val w) := by
  have hw : (r,w) ∈ attachedRows := by
    unfold attachedRows
    rcases h with ⟨n,⟨hr,_,hz⟩|⟨hr,_,hz⟩⟩
    · exact List.mem_append.mpr (.inl
        (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hr,hz⟩)))
    · exact List.mem_append.mpr (.inr
        (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hr,hz⟩)))
  have ha : (leafField r p, loadFunds 140 w) ∈ vectorLeaf.map leafStamp := by
    rw [leaf_funds]
    exact List.mem_flatMap.mpr ⟨(r,w),hw,List.mem_map.mpr ⟨p,List.mem_range.mpr hp,rfl⟩⟩
  obtain ⟨a,hm,he⟩ := List.mem_map.mp ha
  simp only [leafStamp,Prod.mk.injEq] at he
  refine ⟨a,hm,he.1,attained (List.all_eq_true.mp vectorLeaf_ok _ hm),fun i => ?_⟩
  rw [he.2,readFunds i.isLt]

def position (r : Record) (i : ℕ) := if r.arity = 1 then 0 else i

lemma position_lt {r : Record} {i : ℕ} (h : r.ok i = true) : position r i < r.arity := by
  have hh := (of_decide_eq_true h).2.1
  unfold position
  split <;> omega

lemma ratio_position (r : Record) (i : ℕ) : r.ratio (position r i) = r.ratio i := by
  unfold position
  split
  · next h => simp only [Record.ratio,h,if_true]
  · rfl

end OddCoverVectors
#print axioms OddCoverVectors.leaf_attained
