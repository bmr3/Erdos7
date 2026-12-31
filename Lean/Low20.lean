import DirectMove20
import Classes17
import Rules16

/-! The low price is independent of the cell. Use the stabilizer of
the first mark on each shape and compare each shared cost with the
least ceiling of the vertices that map to it. -/
namespace OddCoverLow20
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverDirect20 OddCoverRows18
open scoped Classical
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 22000
set_option Elab.async false
attribute [local irreducible] groups17

abbrev shape (g : ℕ) := frame16 (g/560)
abbrev mark (g : ℕ) := decodeQ16 (g/2%280)

def rowsLow (g : ℕ) := (List.finRange 5).filter (rowOK16 (shape g).r (mark g).2.1)
def colsLow (g : ℕ) := ys16.filter (colOK16 (shape g).b (shape g).c (mark g).2.2)
def lowCount := (groups17.map fun g => (rowsLow g).length * (colsLow g).length).sum

theorem low_count : lowCount = 40698 := by decide +kernel

def live (g : ℕ) :=
  (List.finRange 5).any (rowOK16 (shape g).r (mark g).2.1) &&
  ys16.any (colOK16 (shape g).b (shape g).c (mark g).2.2)

theorem all_live : groups17.all live = true := by decide +kernel

private theorem fixedRow : ∀ r, (r = 0 ∨ r = 2) → ∀ u,
    (List.finRange 5).any (rowOK16 r u) = true → ∀ v, ∃ i : Fin 6,
    rowAction r i u = u ∧ rowOK16 r u (rowAction r i v) = true := by decide +kernel

private theorem fixedCol : ∀ (b : Fin 2) (c : Col), (c = 0 ∨ c = 1) → ∀ u x,
    ys16.any (colOK16 b c (u,x)) = true → ∀ v y, ∃ i : Fin 6,
    yAct16 b c i (u,x) = (u,x) ∧
      colOK16 b c (u,x) (yAct16 b c i (v,y)) = true := by decide +kernel

set_option maxHeartbeats 500000

abbrev Flags := Fin 6 × Fin 6
abbrev action (g : ℕ) (d : Flags) := reorder16 (shape g) d.1 d.2

theorem cover {g : ℕ} (hg : g ∈ groups17) (p : Places) :
    ∃ d : Flags, (action g d).q16 (mark g) = mark g ∧
      ((action g d).v16 p).1 ∈ rowsLow g ∧ ((action g d).v16 p).2 ∈ colsLow g := by
  obtain ⟨hr,hc⟩ := form16 _ _ _ (shape g).form
  have h := List.all_eq_true.mp all_live g hg
  rw [live,Bool.and_eq_true] at h
  obtain ⟨hu,hw⟩ := h
  obtain ⟨i,hi,hi'⟩ := fixedRow _ hr _ hu p.1
  obtain ⟨k,hk,hk'⟩ := fixedCol _ _ hc _ _ hw p.2.1 p.2.2
  refine ⟨(i,k), Prod.ext rfl (Prod.ext hi hk),
    List.mem_filter.mpr ⟨List.mem_finRange _,hi'⟩,List.mem_filter.mpr ⟨?_,hk'⟩⟩
  exact List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

abbrev low (g : ℕ) (p : Places) :=
  rawShort (shape g) 12 9 (firstPrice false mainW) (mark g) p

theorem low_move {g : ℕ} (T : Reorder (shape g)) (h : T.q16 (mark g) = mark g)
    (p : Places) : low g p = low g (T.v16 p) := by
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have he := coarse_eq19 T
    (layer_move T p p u v (P := firstPrice false mainW) (fun _ _ => rfl)) (mark g) u v
  rw [h] at he
  exact congrArg (fun a => up a (coarseDen u v)) he

def shifted (L : ℕ → Places → ℕ) (g : ℕ) (p : Places) (d : Flags) :=
  let T := action g d
  if T.q16 (mark g) = mark g then L g (T.v16.symm p) else L g p

def classCap (L : ℕ → Places → ℕ) (g : ℕ) (p : Places) :=
  univ.inf' (univ_nonempty : (univ : Finset Flags).Nonempty) (shifted L g p)

def Reduced (L : ℕ → Places → ℕ) : Prop :=
  ∀ g ∈ groups17, ∀ x ∈ rowsLow g, ∀ y ∈ colsLow g, low g (x,y) ≤ classCap L g (x,y)

theorem sound {L : ℕ → Places → ℕ} (h : Reduced L) (g : ℕ) (hg : g ∈ groups17) (p : Places) :
    low g p ≤ L g p := by
  obtain ⟨d,hd,hx,hy⟩ := cover hg p
  rw [low_move (action g d) hd p]
  refine (h g hg _ hx _ hy).trans ?_
  refine (Finset.inf'_le (shifted L g ((action g d).v16 p)) (mem_univ d)).trans ?_
  simp only [shifted,hd,if_true,Equiv.symm_apply_apply,le_refl]

theorem reduced_iff (L : ℕ → Places → ℕ) :
    Reduced L ↔ ∀ g ∈ groups17, ∀ p, low g p ≤ L g p := by
  refine ⟨fun h => sound h,?_⟩
  intro h g hg x _ y _
  apply Finset.le_inf'
  intro d _
  let T := action g d
  by_cases he : T.q16 (mark g) = mark g
  · rw [shifted,if_pos he]
    have hh := low_move T he (T.v16.symm (x,y))
    rw [Equiv.apply_symm_apply] at hh
    exact hh.ge.trans (h g hg _)
  · rw [shifted,if_neg he]
    exact h g hg _

end
end OddCoverLow20
#print axioms OddCoverLow20.low_count
#print axioms OddCoverLow20.reduced_iff
