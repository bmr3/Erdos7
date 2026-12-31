import ColTables20

/-! Count the maxima and outer comparisons using the actual plans,
vertex lists and mark sets. A separate formula permits substitution of
other mark restrictions whose cardinality is independent of the row. -/
namespace OddCoverCols20
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots OddCoverAxes
  OddCoverRows18 OddCoverRows19
open scoped Classical
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option Elab.async false
attribute [local irreducible] reps18 maps18 groups17

def volume (f : ℕ → VertY → ℕ) (z : ℕ × ℕ) :=
  2 * leaderWeight19 z * ((ys z.1).map (f z.1)).sum

private theorem row_eq {T : ℕ → Places → Finset VertY} {f : ℕ → VertY → ℕ}
    (h : ∀ g p, (T g p).card = f g p.2) (g w : ℕ) (x : Row) (l : List VertY) :
    (l.map fun y => (trimmed w (x,y) (T g (x,y))).card).sum =
      2 * (kept w x).length * (l.map (f g)).sum := by
  have hk : (kept w x).Nodup := (List.nodup_finRange 5).filter _
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Nat.mul_add]
    simp only [trimmed,card_product,card_univ,Fintype.card_fin,
      List.toFinset_card_of_nodup hk,h,Nat.mul_assoc]

private theorem table_eq {T : ℕ → Places → Finset VertY} {f : ℕ → VertY → ℕ}
    (h : ∀ g p, (T g p).card = f g p.2) (g w : ℕ) (l : List Row) :
    (l.map fun x => ((ys g).map fun y => (trimmed w (x,y) (T g (x,y))).card).sum).sum =
    2 * (l.map fun x => (kept w x).length).sum * ((ys g).map (f g)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,
      row_eq h,Nat.mul_add,Nat.add_mul]

theorem total_eq {T : ℕ → Places → Finset VertY} {f : ℕ → VertY → ℕ}
    (h : ∀ g p, (T g p).card = f g p.2) :
    total T = 12 * (plain19.map (volume f)).sum + 27 * (maps18.map (volume f)).sum := by
  unfold total plans19
  simp_rw [table_eq h]
  exact sum_plans19 fixed18 plain19 maps18 (fun l => (l.map (volume f)).sum)
    profiles_card fixed18_count

def peaks (L : List (ℕ × ℕ)) :=
  (L.map fun z => (leaders19 z.1).length * (ys z.1).length).sum

def amount (g : ℕ) (y : VertY) : ℕ := if (selectY g y).isSome then 2 else 28

private def costTable (m : Fin 5) (w : Flags) : ℕ :=
  let j : Fin 8 := ⟨w.1.toNat + 2*w.2.1.toNat + 4*w.2.2.toNat, by
    rcases w with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide⟩
  ![
    ![784,394,394,160,394,160,160,56],
    ![476,268,320,138,86,34,86,34],
    ![476,320,86,86,268,138,34,34],
    ![476,320,268,138,86,86,34,34],
    ![224,198,68,68,16,16,16,16]] m j

private theorem costTable_eq : ∀ b m w,
    ((reps b m).map fun y => if (pick b w y).isSome then 2 else 28 : List ℕ).sum =
    costTable m w := by decide +kernel

private def shortVolume (z : ℕ × ℕ) :=
  2 * leaderWeight19 z * costTable (kind z.1) (flags z.1)

private theorem amount_eq : volume amount = shortVolume := by
  funext z
  exact congrArg (2 * leaderWeight19 z * ·)
    (costTable_eq (frame16 (z.1/560)).b (kind z.1) (flags z.1))

theorem peak_counts : peaks plain19 = 252 ∧ peaks maps18 = 16253 := by decide +kernel

theorem volume_counts :
    (plain19.map (volume amount)).sum = 4888 ∧ (maps18.map (volume amount)).sum = 1575672 := by
  rw [amount_eq]
  decide +kernel

theorem maxima20 : (∑ r : Profile15, peaks (plans19 r)) = 441855 := by
  unfold plans19
  rw [sum_plans19 fixed18 plain19 maps18 peaks profiles_card fixed18_count,
    peak_counts.1,peak_counts.2]

theorem selection_count : total selection = 42601800 := by
  rw [total_eq (T:=selection) (f:=amount) (fun g p => retained_size g p.2),volume_counts.1,volume_counts.2]

end
end OddCoverCols20
#print axioms OddCoverCols20.total_eq
#print axioms OddCoverCols20.maxima20
#print axioms OddCoverCols20.selection_count
