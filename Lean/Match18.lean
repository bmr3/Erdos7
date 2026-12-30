import Bands17
import ReadTiles18

/-! Identify each computed coefficient and each projected layer with the
24-class bound. No external arithmetic is needed in these identifications. -/
namespace OddCoverAxes.Scan18
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {a : Fields} {n : ℕ} {F : Frame}

lemma total_eq (l : List Grid) (hl : l.Nodup) (f : Weight) :
    total l f = ∑ z ∈ l.toFinset, f z := by
  induction l with
  | nil => simp [total]
  | cons z l ih =>
    obtain ⟨hz,ht⟩ := List.nodup_cons.mp hl
    change f z + total l f = _
    rw [ih ht,List.toFinset_cons,sum_insert (by simpa using hz : z ∉ l.toFinset)]

lemma top_eq (l : List Grid) (f : Weight) :
    tableMax l f = l.toFinset.sup f := by
  apply le_antisymm
  · exact tableMax_le.mpr fun z hz => le_sup (List.mem_toFinset.mpr hz)
  · exact Finset.sup_le fun z hz => tableMax_le.mp (le_refl (tableMax l f)) z
      (List.mem_toFinset.mp hz)

structure Fits (a : Fields) (F : Frame) : Prop where
  b : a.b = F.b
  r : a.r = F.r
  c : a.c = F.c

lemma Valid.rebuild (H : Valid a n) (hf : Fits a F) : a.l.toFinset = F.active := by
  rw [H.cells_eq,hf.b,hf.r,hf.c]

lemma Valid.hits (H : Valid a n) (hf : Fits a F) (b : Fin 2) (c : Col) (k : Block) :
    Scan18.hits a b c k = true ↔ aligned F b c k := by
  simp only [Scan18.hits,List.any_eq_true,decide_eq_true_eq,aligned,
    ← H.rebuild hf,List.mem_toFinset,blk,hf.b,Frame.block]

lemma Valid.peak_eq (H : Valid a n) (hf : Fits a F) (w : Weight)
    (u v : ℕ) (b d : Fin 2) (h : Fin 3) (e : Fin 2) :
    peak a w u v b d h e = bandPeak F w b u v (d,h,e) := by
  simp only [peak,rows,other,same,cols,linked,blocks,high_def,pool,
    total_eq _ H.clean,top_eq,H.rebuild hf,H.hits hf,
    bandPeak,maxRow,opposite,coordC,blockCost,matched,grouped,hingeTable,
    onBlock,Frame.block,blk,tagK,tagC,hf.b,hf.c,side,stripe]

lemma combine_eq (m : ℕ) (g : Bool → ℕ) : combine m g = joinN m g := by
  by_cases h : m = 0 <;> simp [combine,joinN,h]

lemma Valid.tensor_eq (H : Valid a n) (hf : Fits a F) (w : Weight)
    (u v : ℕ) (j : Index) : tensor a w j u v = bandLimit F w j u v := by
  simp only [tensor,combine_eq,H.peak_eq hf,bandLimit,bandFilter]

lemma Valid.band_eq (H : Valid a n) (hf : Fits a F) (j : Index) :
    layer a j = bandLayer F (fun _ => 36032716) j := by
  funext u v p
  have hx : min u 2 = reprX u := by rcases u with _|_|u <;> simp [reprX]
  have hy : min v 1 = reprY v := by cases v <;> simp [reprY]
  rw [layer,H.tensor_eq hf,hf.b,hx,hy,bandLayer,integerDen_eq]
  rfl

theorem Valid.upper (H : Valid a n) (hf : Fits a F) (p : Cube) :
    bandMax F (fun _ => 36032716) p ≤ cap a p := by
  simp only [bandMax,line_le]
  intro b d h e
  rw [← H.band_eq hf]
  exact H.bound (b,d,h,e) p

theorem Valid.high (H : Valid a n) (hf : Fits a F) (p : Cube) :
    rawPeak F 12 9 (hingeTwo (fun _ => 36032716)) p ≤ cap a p :=
  (band_high _ _ _).trans (H.upper hf p)

end
end OddCoverAxes.Scan18
#print axioms OddCoverAxes.Scan18.Valid.high
