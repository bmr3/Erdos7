import MaxClass17

/-! Pooling the two surviving branch labels, three sorts of columns and
two sorts of blocks gives 24 labels, retaining the initial branch as well.
The maxima here are applied to marginals before any layer is projected. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

def grouped {n m : ℕ} (tag : Fin n → Fin m) (i : Fin m) (f : Fin n → ℕ) :=
  line fun j => if tag j = i then f j else 0

lemma grouped_ge {n m : ℕ} (tag : Fin n → Fin m) (j : Fin n) (f : Fin n → ℕ) :
    f j ≤ grouped tag (tag j) f := by
  have h := line_le.mp (le_refl (grouped tag (tag j) f)) j
  simpa only [if_true] using h

def stripe (F : Frame) (c : Col) : Fin 3 := if c = 0 then 0 else if c = F.c then 1 else 2
def side (F : Frame) (k : Block) : Fin 2 := if k.val < 3 + F.b.val then 0 else 1
abbrev Band := Fin 2 × Fin 3 × Fin 2
abbrev Index24 := Fin 2 × Band
def band (F : Frame) (p : Position) : Band := (p.1,stripe F p.2.1,side F p.2.2)

def matched (F : Frame) (w : Weight) (b : Fin 2) (h : Fin 3) (e : Fin 2) :=
  grouped (stripe F) h fun c => grouped (side F) e fun k =>
    if aligned F b c k then (hingeTable F w).block k else 0

def blockCost (F : Frame) (w : Weight) (b : Fin 2) (h : Fin 3) (e : Fin 2) (v : ℕ) :=
  let H := hingeTable F w
  max ((v+1) * matched F w b h e)
    (H.largest + v*grouped (side F) e H.block)

lemma blockCost_bound (F : Frame) (w : Weight) (b : Fin 2) (c : Col) (k : Block) (v : ℕ) :
    cappedBlock F w b c k + v*(hingeTable F w).block k ≤
      blockCost F w b (stripe F c) (side F k) v := by
  unfold cappedBlock blockCost
  dsimp only
  split_ifs with ha
  · refine le_trans ?_ (le_max_left _ _)
    rw [Nat.succ_mul,Nat.add_comm]
    have hk : (hingeTable F w).block k ≤ matched F w b (stripe F c) (side F k) := by
      unfold matched
      refine le_trans ?_ (grouped_ge (stripe F) c _)
      refine le_trans ?_ (grouped_ge (side F) k _)
      simp only [ha,if_true]
      exact le_rfl
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hk) hk
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (grouped_ge (side F) k _)) _) (le_max_right _ _)

def bandPeak (F : Frame) (w : Weight) (b : Fin 2) (u v : ℕ) (p : Band) :=
  let H := hingeTable F w
  let d := p.1
  let h := p.2.1
  let e := p.2.2
  let x := maxRow F w d
  ((if b = d then x else grouped (stripe F) h (opposite F w b)) +
    grouped (stripe F) h (fun c => ∑ z ∈ F.active, coordC w b c z)) +
    u*x + v*grouped (stripe F) h H.col + blockCost F w b h e v +
    H.largest*((u+1)*(v+1))

lemma bandPeak_bound (F : Frame) (w : Weight) (b : Fin 2) (u v : ℕ) (p : Position) :
    branchPeak F w b u v p ≤ bandPeak F w b u v (band F p) := by
  obtain ⟨d,c,k⟩ := p
  have hr : (if b = d then maxRow F w d else opposite F w b c) ≤
      (if b = d then maxRow F w d else grouped (stripe F) (stripe F c) (opposite F w b)) := by
    split_ifs
    · exact le_rfl
    · exact grouped_ge _ _ _
  have hc := grouped_ge (stripe F) c (fun a => ∑ z ∈ F.active, coordC w b a z)
  have he := Nat.mul_le_mul_left v (grouped_ge (stripe F) c (hingeTable F w).col)
  have hk := blockCost_bound F w b c k v
  dsimp only [branchPeak,bandPeak,band]
  omega

def bandFilter (f : Band → ℕ) (p : Band) (x y z : Bool) :=
  axis z p.2.2 fun e => axis y p.2.1 fun h => axis x p.1 fun d => f (d,h,e)

lemma bandFilter_bound (F : Frame) (w : Weight) (b : Fin 2) (u v : ℕ)
    (p : Position) (x y z : Bool) :
    narrowed (branchPeak F w b u v) p x y z ≤
      bandFilter (bandPeak F w b u v) (band F p) x y z := by
  apply narrowed_le.mpr
  intro r hx hy hz
  have H := le_refl (bandFilter (bandPeak F w b u v) (band F p) x y z)
  simp only [bandFilter,axis_le] at H
  exact (bandPeak_bound F w b u v r).trans
    (H (side F r.2.2) (fun he => congrArg (side F) (hz he))
      (stripe F r.2.1) (fun he => congrArg (stripe F) (hy he)) r.1 hx)

def bandLimit (F : Frame) (w : Weight) (j : Index24) (u v : ℕ) :=
  joinN u fun x => joinN v fun y => joinN v fun z =>
    bandFilter (bandPeak F w j.1 u v) j.2 x y z

lemma bandLimit_bound (F : Frame) (w : Weight) (j : Label) (u v : ℕ) :
    limited F w j u v ≤ bandLimit F w (j.1,band F j.2) u v := by
  have mono {n : ℕ} {f g : Bool → ℕ} (h : ∀ x, f x ≤ g x) : joinN n f ≤ joinN n g :=
    Nat.add_le_add (h _) (Nat.mul_le_mul_left _ (h _))
  exact mono fun x => mono fun y => mono fun z => bandFilter_bound F w j.1 u v j.2 x y z

def bandLayer (F : Frame) (w : Weight) (j : Index24) : LayerTable :=
  fun u v p => up
    (bandLimit F (weightAt F.b w (reprX u) (reprY v) p) j u v) (coarseDen u v)

lemma cut_mono {a b : LayerTable} (h : ∀ u v p, a u v p ≤ b u v p) (p : Cube) :
    (cut 1 11 8 a).eval p ≤ (cut 1 11 8 b).eval p := by
  simp only [Slices.eval,cut,sumN_eq]
  exact Nat.add_le_add
    (Nat.add_le_add (sum_le_sum fun _ _ => h _ _ _)
      (sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _ _ _))
    (Nat.add_le_add (sum_le_sum fun _ _ => h _ _ _)
      (sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _ _ _))

def bandMax (F : Frame) (w : Weight) (p : Cube) :=
  line fun b => line fun d => line fun h => line fun e =>
    (cut 1 11 8 (bandLayer F w (b,d,h,e))).eval p

theorem bandMax_bound (F : Frame) (w : Weight) (p : Cube) :
    classMax F w p ≤ bandMax F w p := by
  have H := le_refl (bandMax F w p)
  simp only [bandMax,line_le] at H
  simp only [classMax,line_le]
  intro b d c k
  refine le_trans ?_ (H b d (stripe F c) (side F k))
  unfold classCost
  apply cut_mono
  intro u v q
  unfold classLayer bandLayer up
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
    (bandLimit_bound _ _ (b,d,c,k) u v) _) _)

theorem band_high (F : Frame) (w : Weight) (p : Cube) :
    rawPeak F 12 9 (hingeTwo w) p ≤ bandMax F w p :=
  (classMax_le F w p).trans (bandMax_bound F w p)

theorem band_count : Fintype.card Index24 = 24 := by simp [Index24,Band]

end
end OddCoverAxes
#print axioms OddCoverAxes.band_high
