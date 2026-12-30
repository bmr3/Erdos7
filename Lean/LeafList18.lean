import LeafCover16
import Mathlib.Data.List.Nodup

/-! Index the secondary inequalities by the admissible columns only. -/
namespace OddCoverSecondary
open OddCoverReserve OddCoverWords
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

abbrev Linked18 := Record × Entry × ℕ

def linked18 : List Linked18 :=
  projectionRows.zip (ProjectionReserve13.entries.zip ProjectionRows12.data) ++
  terminalRows.zip (TerminalReserve13.entries.zip TerminalRows12.data)

def positions18 (r : Record) : List ℕ := (List.range r.arity).filter r.ok

def columns18 : List (Linked18 × ℕ) :=
  linked18.flatMap fun x => (positions18 x.1).map (x, ·)

theorem columns18_count : columns18.length = 1428 := by decide +kernel

/-- The single-column rows with sentinel 280 use no second mark. -/
def hidden18 (r : Record) := r.arity == 1 && r.i == 280

theorem hidden18_count :
    (columns18.filter (fun x => hidden18 x.1.1)).length = 28 := by decide +kernel

def groupKey18 (x : Linked18) : ℕ :=
  let r := x.1
  ((r.j*18 + r.h)*18 + r.l)*281 + r.i

theorem groupKeys18_nodup : (linked18.map groupKey18).Nodup := by decide +kernel

attribute [local irreducible] linked18

theorem columns18_nodup : columns18.Nodup := by
  have h := List.Nodup.of_map _ groupKeys18_nodup
  refine List.nodup_flatMap.mpr ⟨fun x _ => ?_, h.imp ?_⟩
  · apply List.Nodup.map (fun i k e => (Prod.mk.inj e).2)
    exact List.nodup_range.filter _
  · intro x y hne z hx hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,_,he⟩ := List.mem_map.mp hy
    exact hne (Prod.mk.inj he).1.symm

lemma Attached.linked18_mem {r : Record} {e : Entry} {w : ℕ} (h : Attached r e w) :
    (r,e,w) ∈ linked18 := by
  unfold linked18
  rcases h with ⟨n,⟨hr,he,hw⟩|⟨hr,he,hw⟩⟩
  · exact List.mem_append.mpr (.inl (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
      ⟨hr,List.getElem?_zip_eq_some.mpr ⟨he,hw⟩⟩)))
  · exact List.mem_append.mpr (.inr (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
      ⟨hr,List.getElem?_zip_eq_some.mpr ⟨he,hw⟩⟩)))

lemma Attached.column18_mem {r : Record} {e : Entry} {w k : ℕ} (h : Attached r e w)
    (hk : k < r.arity) (ho : r.ok k = true) :
    ((r,e,w),k) ∈ columns18 :=
  List.mem_flatMap.mpr ⟨_,h.linked18_mem,List.mem_map.mpr
    ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr hk,ho⟩,rfl⟩⟩

end OddCoverSecondary
#print axioms OddCoverSecondary.columns18_count
#print axioms OddCoverSecondary.hidden18_count
#print axioms OddCoverSecondary.columns18_nodup
