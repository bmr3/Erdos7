import Cached18

/-! Soundness of the cache. Only 203 triples of layer types and relevant
vertex coordinates need checking. Every label retains its own slice totals. -/
namespace OddCoverAxes.Scan18
open OddCoverShape Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {a : Fields} {n : ℕ}

theorem same_tile {A B : Tile} (h : equal A B = true) : A = B := by
  simp only [equal,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,List.mem_finRange,
    true_implies] at h
  have hx : A.X = B.X := funext fun i => (h.2 i).1.1
  have hc : A.C = B.C := funext h.1.2
  have hk : A.K = B.K := funext fun i => (h.2 i).1.2
  have ho : A.O = B.O := funext fun i => funext fun j => ((h.2 i).2 j).1.2
  have hs : A.S = B.S := funext fun i => funext fun j => ((h.2 i).2 j).1.1
  have hl : A.L = B.L := funext fun i => funext fun j => funext (((h.2 i).2 j).2)
  have hm := h.1.1
  cases A
  cases B
  simp_all only

theorem Valid.stored (H : Valid a n) (u v : ℕ) (p : Cube) :
    tile a (weightAt a.b (fun _ => 36032716) (min u 2) (min v 1) p) = saved n u v p := by
  obtain ⟨x,y,z⟩ := p
  have hr := H.row x
  have h1 := H.one
  have h2 := H.two
  simp only [testRow,testTail,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,
    true_implies] at hr h1 h2
  have f (t : ℕ) : min (t+1) 1 = 1 := by omega
  have g (t : ℕ) : min (t+2) 2 = 2 := by omega
  have hX (m : ℕ) (b : Fin 2) (w : Weight) (v : ℕ) :
      weightAt b w (m+1) v (x,y,z) = weightAt b w (m+1) v (0,y,z) := by
    cases m <;> rfl
  have hY (b : Fin 2) (w : Weight) (u : ℕ) :
      weightAt b w u 1 (x,y,z) = weightAt b w u 1 (x,0,0) := by rfl
  rcases u with _|_|u <;> cases v
  · exact same_tile (hr.2 y z)
  · rw [f,hY]
    exact same_tile hr.1
  · rw [show min 1 2 = 1 by decide,hX]
    exact same_tile (h1.2 y z)
  · rw [show min 1 2 = 1 by decide,f,hY]
    exact same_tile h1.1
  · rw [g,hX]
    exact same_tile (h2.2 y z)
  · rw [g,f,hY]
    exact same_tile h2.1

theorem Valid.layer_eq (H : Valid a n) (j : Index) :
    layer a j = tileLayer n j := by
  funext u v p
  unfold layer tileLayer
  rw [← H.stored]
  rfl

theorem Valid.bound (H : Valid a n) (j : Index) (p : Cube) :
    (cut 1 11 8 (layer a j)).eval p ≤ cap a p := by
  obtain ⟨q,hq⟩ := H.each j
  simp only [agree,Bool.and_eq_true,below,List.all_eq_true,List.mem_finRange,true_implies,
    decide_eq_true_eq] at hq
  rw [H.layer_eq,sliceTest_eq hq.1]
  exact hq.2 p.1 p.2.1 p.2.2

end
end OddCoverAxes.Scan18
#print axioms OddCoverAxes.Scan18.Valid.bound
