import FreeRun21
import Tasks20

/-! In a separate layer there is no restriction on either the column or
the block of the auxiliary placement. Only the direct exchange is needed.
For positive vertical depth, the exchange may also ignore the penalties
from both coordinates of the residual vertical vertex. -/
namespace OddCoverFree21
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverSlots OddCoverPacked
  OddCoverInteger OddCoverRows18 OddCoverRows19 OddCoverAxes OddCoverBits20
  OddCoverClosure20
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
attribute [local irreducible] maps18 selected20 valid targets

def picked (g : ℕ) (f : Bool) (y : VertY) :=
  axis.filter fun s => (targets (sideOf g) f s).testBit (offset g + code y)

def keepY (g : ℕ) (f : Bool) (y : VertY) : Finset VertY :=
  if valid g then (picked g f y).toFinset else univ

theorem exchange {g : ℕ} {p : Places} {s : VertY} {f : Bool}
    (hs : s ∉ keepY g f p.2) :
    ∃ t ∈ keepY g f p.2, Reaches (frame16 (g/560)) (policy g p f) s t := by
  by_cases h : valid g = true
  · have hr : slice g (book (sideOf g)).root = all28 :=
      by unfold valid at h; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    have hv : (book (sideOf g)).root.testBit (offset g + code p.2) = true := by
      rw [← slice_spec,hr,OddCoverBits20.whole]
    have mem (y : VertY) : y ∈ keepY g f p.2 ↔
        (targets (sideOf g) f y).testBit (offset g + code p.2) = true := by
      simp only [keepY,h,if_true,picked,List.mem_toFinset,List.mem_filter,in_axis,true_and]
    obtain ⟨t,ht,he⟩ := route (sideOf g) f _ s hv
      (Bool.eq_false_iff.mpr (fun hx => hs ((mem s).mpr hx)))
    exact ⟨t,(mem t).mpr ht,trace_pass he (here_sound h p f)⟩
  · simp [keepY,h] at hs

def reachLayer (r : Profile15) (g w : ℕ) (b : Fin 2) : LayerTable :=
  fun u v p =>
    let F := frame16 (g/560)
    let M := weighted (leadingSite F p) 0 (vertexCode p) (terms g r) u v
    up (((kept w p.1).toFinset ×ˢ keepY g (v != 0) p.2).sup (candidate F M b u v))
      (denX u * denY v)

variable {g w : ℕ} {r : Profile15}

theorem layer_eq (hw : (g,w) ∈ plans19 r)
    (b : Fin 2) (p : Places) (u v : ℕ) (hu : u < 12) (hv : v < 9) :
    freeLayer20 (frame16 (g/560)) (terms g r) b u v p = reachLayer r g w b u v p := by
  let F := frame16 (g/560)
  let M := weighted (leadingSite F p) 0 (vertexCode p) (terms g r) u v
  let f := candidate F M b u v
  suffices h : univ.sup f = ((kept w p.1).toFinset ×ˢ keepY g (v != 0) p.2).sup f from
    congrArg (fun n => up n (denX u * denY v)) h
  apply le_antisymm
  · refine Finset.sup_le ?_
    rintro ⟨i,y⟩ _
    have hr : ∃ j ∈ (kept w p.1).toFinset, f (i,y) ≤ f (j,y) := by
      by_cases hi : i ∈ (kept w p.1).toFinset
      · exact ⟨i,hi,le_rfl⟩
      obtain ⟨hj,hd⟩ := substitute19 hw p.1 i hi
      have hn : i ≠ moveTo w p.1 i := fun e => hi (e.symm ▸ hj)
      have hm := (row_prices19 g r p _ _ hn hd u hu v hv).move hn hd.2.1
      exact ⟨_,hj,replace_row hm b y⟩
    obtain ⟨j,hj,he⟩ := hr
    refine he.trans ?_
    by_cases hy : y ∈ keepY g (v != 0) p.2
    · exact Finset.le_sup (f:=f) (mem_product.mpr ⟨hj,hy⟩)
    obtain ⟨z,hz,h⟩ := exchange (p:=p) hy
    have hpos : (v != 0) = true → 0 < v := by cases v <;> simp
    exact (compares (layer_policy g r p u v hpos) h b j).trans
      (Finset.le_sup (f:=f) (mem_product.mpr ⟨hj,hz⟩))
  · exact Finset.sup_le fun i _ => Finset.le_sup (f:=f) (mem_univ i)

theorem cut_eq (hw : (g,w) ∈ plans19 r) (b : Fin 2) (p : Places) :
    (cut 1 11 8 (keptLayer20 retain20 r g w b)).eval p =
    (cut 1 11 8 (reachLayer r g w b)).eval p := by
  rw [← cut_free_eq20 good20 hw]
  simp only [Slices.eval,cut,sumN_eq]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)
  · exact sum_congr rfl fun u hu => layer_eq hw b _ u 0
      ((mem_range.mp hu).trans (by decide)) (by decide)
  · refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    exact layer_eq hw b _ u (v+1) ((mem_range.mp hu).trans (by decide))
      (Nat.succ_lt_succ (mem_range.mp hv))
  · refine sum_congr rfl fun u hu => ?_
    exact layer_eq hw b _ (1+u) 0 (Nat.add_lt_add_left (mem_range.mp hu) 1) (by decide)
  · refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    exact layer_eq hw b _ _ _ (Nat.add_lt_add_left (mem_range.mp hu) 1)
      (Nat.succ_lt_succ (mem_range.mp hv))

def Separate21 (B : Budget) : Prop :=
  ∀ r, ∀ z ∈ plans19 r, ∀ x ∈ leaders19 z.1, ∀ y ∈ OddCoverCols20.ys z.1,
    (r,z.1,(x,y)) ∉ selected20 → ∀ b : Fin 2,
    (cut 1 11 8 (reachLayer r z.1 z.2 b)).eval (x,y) ≤ B r z.1 (x,y)

theorem separate_iff (B : Budget) : Separate B ↔ Separate21 B := by
  constructor
  · rintro h r ⟨g,w⟩ hw x hx y hy hn b
    rw [← cut_eq hw]
    exact h r (g,w) hw x hx y hy hn b
  · rintro h r ⟨g,w⟩ hw x hx y hy hn b
    rw [cut_eq hw]
    exact h r (g,w) hw x hx y hy hn b

end
end OddCoverFree21
#print axioms OddCoverFree21.layer_eq
#print axioms OddCoverFree21.separate_iff
