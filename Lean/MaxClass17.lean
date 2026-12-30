import ClassPeak17

/-! A 112-class upper bound with the original ceilings. The three
coordinate projections run over two branches, four columns and seven
blocks. The chosen class is fixed across layers. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

abbrev Label := Fin 2 × Position

def narrowed (f : Position → ℕ) (p : Position) (x y z : Bool) :=
  axis z p.2.2 fun c => axis y p.2.1 fun b => axis x p.1 fun a => f (a,b,c)

lemma narrowed_le {f : Position → ℕ} {p : Position} {x y z : Bool} {n : ℕ} :
    narrowed f p x y z ≤ n ↔
    ∀ r : Position, (x = true → r.1 = p.1) → (y = true → r.2.1 = p.2.1) →
      (z = true → r.2.2 = p.2.2) → f r ≤ n := by
  simp only [narrowed,axis_le]
  exact ⟨fun h r hx hy hz => h _ hz _ hy _ hx,
    fun h c hc b hb a ha => h (a,b,c) ha hb hc⟩

def limited (F : Frame) (w : Weight) (j : Label) (u v : ℕ) :=
  joinN u fun x => joinN v fun y => joinN v fun z =>
    narrowed (branchPeak F w j.1 u v) j.2 x y z

lemma limited_le (F : Frame) (w : Weight) (j : Quad) (u v : ℕ) :
    coarse F (hingeTwo w) j u v ≤ limited F w (j.1,collapse j.2) u v := by
  have mono {n : ℕ} {f g : Bool → ℕ} (h : ∀ x, f x ≤ g x) : joinN n f ≤ joinN n g :=
    Nat.add_le_add (h _) (Nat.mul_le_mul_left _ (h _))
  refine mono fun x => mono fun y => mono fun z => Finset.sup_le fun r hr => ?_
  obtain ⟨hx,hy,hz⟩ := (mem_filter.mp hr).2
  exact (branchPeak_bound F w j.1 u v r).trans
    (narrowed_le.mp le_rfl (collapse r) (fun e => congrArg branch (hx e)) hy hz)

def classLayer (F : Frame) (w : Weight) (j : Label) : LayerTable :=
  fun u v p => up
    (limited F (weightAt F.b w (reprX u) (reprY v) p) j u v) (coarseDen u v)

lemma classLayer_independent (F : Frame) (w : Weight) (j : Label) :
    Independent 1 (classLayer F w j) := by
  intro u v p q hx hy
  have he : weightAt F.b w u v p = weightAt F.b w u v q := by
    funext z
    have he1 : topX (rowUnit p z) u = topX (rowUnit q z) u := by
      rcases u with _|_|u
      · simp only [rowUnit,hx (by decide)]
      · rfl
      · rfl
    have he2 : topY (colUnit F.b p z) v = topY (colUnit F.b q z) v := by
      cases v with
      | zero => simp only [colUnit,hy rfl]
      | succ v => rfl
    rw [weightAt,weightAt,he1,he2]
  rw [classLayer,classLayer,← weightAt_repr,← weightAt_repr,he]

def classCost (F : Frame) (w : Weight) (j : Label) (p : Cube) :=
  (cut 1 11 8 (classLayer F w j)).eval p

theorem classCost_le (F : Frame) (w : Weight) (j : Quad) (p : Cube) :
    rawShort F 12 9 (hingeTwo w) j p ≤ classCost F w (j.1,collapse j.2) p := by
  rw [classCost,(classLayer_independent _ _ _).eval,uncached,rawShort]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  rw [OddCoverInteger.first,weightAt_eq,classLayer,← weightAt_repr,up,up]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
    (limited_le _ _ j u v) _) _)

def classMax (F : Frame) (w : Weight) (p : Cube) :=
  line fun b => line fun d => line fun c => line fun k =>
    classCost F w (b,d,c,k) p

theorem classMax_le (F : Frame) (w : Weight) (p : Cube) :
    rawPeak F 12 9 (hingeTwo w) p ≤ classMax F w p := by
  have h : ∀ j, classCost F w j p ≤ classMax F w p := by
    have hh : classMax F w p ≤ classMax F w p := le_rfl
    simpa only [classMax,line_le,Prod.forall] using hh
  exact Finset.sup_le fun j _ => (classCost_le F w j p).trans (h _)

theorem class_count : Fintype.card Label = 112 := by
  simp [Label,Position,Col,Block]

end
end OddCoverAxes
#print axioms OddCoverAxes.classMax_le
