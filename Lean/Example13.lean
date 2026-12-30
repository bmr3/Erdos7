import Collision13

/-!
# Why the four-incidence condition alone cannot finish the proof

A legal layout with 60 distinct short vectors, for which every free
point has four simultaneous anchors with the same nonzero tail.
The layout itself misses the word which is one in the third coordinate.
-/
namespace OddCoverExample
open OddCoverLive OddCoverMixed OddCoverTriple OddCoverMargin OddCoverBridge Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def D (i : Fin 60) : Fin 9 → ℕ :=
  ![(i.val / 15) % 2, i.val / 30, 1 + i.val % 3, i.val % 15 / 3 % 3, i.val % 15 / 9, 0,0,0,0]

def T (i : Fin 60) : Fin 9 → ℕ := ![i.val % 3, i.val % 15 / 3,0,0,0,0,0,0,0]

theorem admissible : Function.Injective D ∧ (∀ i, D i ≠ 0) ∧
    ∀ i, OddCoverMargin.small short D i := by
  have separate : ∀ i j, D i 0 = D j 0 → D i 1 = D j 1 → D i 2 = D j 2 →
      D i 3 = D j 3 → D i 4 = D j 4 → i = j := by decide +kernel
  refine ⟨fun i j h => separate i j (congrFun h 0) (congrFun h 1) (congrFun h 2)
    (congrFun h 3) (congrFun h 4),fun i he => ?_,?_⟩
  · exact (Nat.ne_of_gt (show 0 < D i 2 from Nat.add_pos_left (by decide) _)) (congrFun he 2)
  · exact (by decide +kernel : ∀ i j, D i j ≤ short j)

theorem all_free (z : Point) : free D T z.1 z.2 :=
  fun i _ => ⟨2,by decide,Nat.add_pos_left (by decide : 0 < 1) _⟩

def label (z : Point) (r : Fin 4) : Fin 60 :=
  ⟨z.1 % 3 + 3*(z.2 % 5) + 15*r.val, by omega⟩

theorem anchored (z : Point) (r : Fin 4) : Anchor D T z.1 z.2 (label z r) := by
  have a : T (label z r) 0 = z.1 % 3 := by
    change (z.1 % 3 + 3*(z.2 % 5) + 15*r.val) % 3 = _
    omega
  have b : T (label z r) 1 = z.2 % 5 := by
    change (z.1 % 3 + 3*(z.2 % 5) + 15*r.val) % 15 / 3 = _
    omega
  have x : D (label z r) 0 ≤ 1 := by
    change (label z r).val / 15 % 2 ≤ 1
    omega
  have y : D (label z r) 1 ≤ 1 := by
    change (label z r).val / 30 ≤ 1
    omega
  rw [Anchor,a,b]
  have hx : z.1 ≡ z.1 % 3 [MOD 3^1] := by simp [Nat.ModEq]
  have hy : z.2 ≡ z.2 % 5 [MOD 5^1] := by simp [Nat.ModEq]
  exact ⟨hx.of_dvd (pow_dvd_pow 3 x),hy.of_dvd (pow_dvd_pow 5 y)⟩

theorem common (z : Point) (r : Fin 4) :
    tailVector D (label z r) = tailVector D (label z 0) := by
  have a : (label z r).val % 3 = (label z 0).val % 3 := by
    simp only [label, Fin.val_zero];omega
  have b : (label z r).val % 15 = (label z 0).val % 15 := by
    simp only [label, Fin.val_zero];omega
  change [1+(label z r).val%3,(label z r).val%15/3%3,(label z r).val%15/9,0,0,0,0] =
    [1+(label z 0).val%3,(label z 0).val%15/3%3,(label z 0).val%15/9,0,0,0,0]
  rw [a,b]

theorem every_point (z : Point) : dense D T z := by
  refine ⟨tailVector D (label z 0),?_⟩
  refine le_trans (show 4 ≤ (univ : Finset (Fin 4)).card by simp) ?_
  apply card_le_card_of_injOn (label z)
  · intro r _
    change label z r ∈ hits D T z (tailVector D (label z 0))
    unfold hits
    rw [mem_filter]
    exact ⟨mem_univ _,anchored z r,common z r⟩
  · intro i _ j _ h
    have := congrArg Fin.val h
    simp only [label] at this
    omega

theorem misses : ¬ AllWords D T := by
  intro H
  obtain ⟨i,hi⟩ := H (fun _ => 1)
  have h : 1 ≡ 0 [MOD 7^(1+i.val%3)] := hi 2
  have h' := h.of_dvd (pow_dvd_pow 7 (by omega : 1 ≤ 1+i.val%3))
  exact (by decide +kernel : ¬ (1 ≡ 0 [MOD 7^1])) h'

theorem example_layout : ∃ (d t : Table 60), Function.Injective d ∧ (∀ i, d i ≠ 0) ∧
    (∀ i, OddCoverMargin.small short d i) ∧ (∀ z : Point, free d t z.1 z.2 ∧ dense d t z) ∧
    ¬AllWords d t :=
  ⟨D,T,admissible.1,admissible.2.1,admissible.2.2,fun z => ⟨all_free z,every_point z⟩,misses⟩

end OddCoverExample
#print axioms OddCoverExample.example_layout
