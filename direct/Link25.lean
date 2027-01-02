import Direct25

namespace OddDirect25
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

theorem maxBound {α : Type} {l : List α} {f : α → Nat} {K : Nat}
    (h : ∀ x ∈ l, f x ≤ K) : vmax l f ≤ K := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    exact Nat.max_le.mpr ⟨h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

theorem sumBound {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem check_sound {a : Instance} {u v K y : Nat}
    (test : checks a u v K = true) (hy : y ∈ cells a.shape) :
    second a u v y ≤ packed K y := by
  have h : vmax (List.range 140) (fun r => secondary a u v r y) ≤ packed K y * den u v := by
    apply maxBound
    intro r hr
    have e := List.all_eq_true.mp test r hr
    exact of_decide_eq_true (List.all_eq_true.mp e y hy)
  have pos : 0 < den u v := by
    unfold den
    apply Nat.mul_pos
    · split
      · decide
      · split
        · decide
        · exact Nat.pow_pos (by decide)
    · split
      · decide
      · exact Nat.pow_pos (by decide)
  unfold second rounded
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).2
  rw [Nat.succ_mul]
  omega

def boxSum (f : Nat → Nat → Nat) :=
  ((List.range 12).map fun u => ((List.range 9).map (f u)).sum).sum

def secondSum (a : Instance) :=
  vmax (cells a.shape) fun y => boxSum (fun u v => second a u v y)

def band (a : Instance) (u : Nat) (ts : List Nat) :=
  (List.range 9).all (fun v => checks a u v (ts[v]?.getD 0))

def fits (a : Instance) (T : List (List Nat)) (C : Nat) :=
  (cells a.shape).all fun y => decide (
    boxSum (fun u v => packed (((T[u]?.getD [])[v]?).getD 0) y) ≤ C)

theorem complete {a : Instance} {T : List (List Nat)} {C : Nat}
    (h : ∀ u < 12, band a u (T[u]?.getD []) = true) (hf : fits a T C = true) :
    secondSum a ≤ C := by
  apply maxBound
  intro y hy
  refine Nat.le_trans ?_ (of_decide_eq_true (List.all_eq_true.mp hf y hy))
  unfold boxSum
  apply sumBound
  intro u hu
  apply sumBound
  intro v hv
  exact check_sound (List.all_eq_true.mp (h u (List.mem_range.mp hu)) v hv) hy

end OddDirect25
#print axioms OddDirect25.complete
