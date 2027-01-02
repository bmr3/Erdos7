import VerticalDef27

namespace Vertical27
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18 OddCoverAxes
open OddCoverBatch21 OddCoverSymmetry25 Finset Wide26
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option Elab.async false
attribute [local irreducible] price frame16

theorem item_eq {j g : ℕ} {T : Book} (h : Masked26.valid g = true) (ht : correct T = true)
    (hj : j < 8) (p : Places) (b : Fin 2) (s : Places) (z : Grid)
    (hz : z ∈ Local25.cells25 g) (i : Fin 39) :
    let t := item g p.1 b T s z
    let P := rate g (lane i) p 0 (j+1) z
    let n := base (frame16 (g/560)) b 0 (j+1) s z
    t.1 * slot t.2.1 (39*j+i.val) = P n ∧
    t.1 * slot t.2.2 (39*j+i.val) = P (n+(1*(j+2))) := by
  have hm : mass g z.1 z.2 ∈ Masked26.weights := by
    simpa using List.all_eq_true.mp h z hz
  have hc : Masked26.code g b s z < 12 ∧
      Panel26.arg 0 (Masked26.code g b s z) (j+1) =
        base (frame16 (g/560)) b 0 (j+1) s z := by
    simp only [Masked26.code,Panel26.arg,base]
    split_ifs <;> simp <;> omega
  have h₂ := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ht _ hm) _
    (List.mem_range.mpr hc.1)) j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,beq_iff_eq,hc.2] at h₂
  dsimp only [item,rate,lane]
  rw [← Panel26.cut_lane _ _ _ i.isLt, ← Panel26.cut_lane _ _ _ i.isLt,
    h₂.1,h₂.2,Nat.one_mul]
  exact ⟨rfl,rfl⟩

theorem point {g j D : ℕ} {T : Book} (h : Masked26.valid g = true)
    (ht : correct T = true) (p : Places) (b : Fin 2) (s : Places)
    (hh : checkBill ((Local25.cells25 g).map (item g p.1 b T s)) D = true)
    (hj : j < 8) (i : Fin 39) :
    candidate (frame16 (g/560)) (rate g (lane i) p 0 (j+1)) b 0 (j+1) s ≤
      slot D (39*j+i.val) := by
  have hi : 39*j+i.val < width := by unfold width;omega
  obtain ⟨hs,a,ha,hb⟩ := sound hh hi
  let P := rate g (lane i) p 0 (j+1)
  let F := frame16 (g/560)
  let x := base F b 0 (j+1) s
  let f := item g p.1 b T s
  have hm (z : Grid) (hz : z ∈ Local25.cells25 g) : f z ∈ (Local25.cells25 g).map f :=
    List.mem_map.mpr ⟨z,hz,rfl⟩
  have hz0 (z : Grid) (hz : z ∈ Local25.cells25 g) :
      slot (before (f z)) (39*j+i.val) = P z (x z) ∧
      slot (after (f z)) (39*j+i.val) = P z (x z + 1*(j+2)) := by
    have he := item_eq h ht hj p b s z hz i
    have hr := small_slots (hs (f z) (hm z hz)) hi
    exact ⟨hr.1.1.trans he.1,hr.2.1.trans he.2⟩
  have hv : value F P x ≤
      ((Local25.cells25 g).map (fun z => slot (before (f z)) (39*j+i.val))).sum := by
    unfold value
    change ∑ z ∈ (frame16 (g/560)).active, P z (x z) ≤ _
    rw [← Local25.cells_set]
    apply le_trans (Local25.listUpper _ _)
    exact (congrArg List.sum (List.map_congr_left fun z hz => (hz0 z hz).1.symm)).le
  have hg : gain F P x (1*(j+2)) ≤ a := by
    apply Finset.sup_le
    intro z hz
    have hz' : z ∈ Local25.cells25 g := List.mem_toFinset.mp (by rw [Local25.cells_set];exact hz)
    have hz'' := hb (f z) (hm z hz')
    rw [(hz0 z hz').1,(hz0 z hz').2] at hz''
    exact hz''
  rw [List.map_map] at ha
  exact le_trans (Nat.add_le_add hv hg) ha.le

lemma slot_lower {ts : List Triple} {t : Triple} {D i : ℕ} (hi : i < width)
    (hn : ts.length ≤ 20) (hs : ∀ z ∈ ts, small z = true)
    (hm : t ∈ ts) (hD : fits D = true)
    (ho : subok (D + before t) ((ts.map before).sum + after t) = true) :
    slot D i + slot (before t) i ≤
      (ts.map (fun u => slot (before u) i)).sum + slot (after t) i := by
  have ha {j : ℕ} (hj : j < width) : slot (D+before t) j = slot D j + slot (before t) j := by
    apply slot_add
    intro k hk
    have a := fits_slot hD (hk.trans_lt hj)
    have b := (small_slots (hs t hm) (hk.trans_lt hj)).1.2
    unfold B U at *
    omega
  have h₀ := okSlot ho hi (by
    intro j hj
    have a := fits_slot hD (hj.trans_lt hi)
    have b := (small_slots (hs t hm) (hj.trans_lt hi)).1.2
    rw [ha (hj.trans_lt hi)]
    unfold U at *
    omega)
  have h₁ := sum_slots ts hn hs
  have h₂ : slot ((ts.map before).sum + after t) i =
      slot (ts.map before).sum i + slot (after t) i := by
    apply slot_add
    intro k hk
    have a := (h₁ k (hk.trans_lt hi)).2
    have b := (small_slots (hs t hm) (hk.trans_lt hi)).2.2
    unfold B U at *
    omega
  rw [h₂,(h₁ i hi).1,ha hi] at h₀
  omega

theorem floor_bound {T : Book} {w : Test} (h : Masked26.valid w.g = true)
    (ht : correct T = true) (hl : lower T w = true)
    {j : ℕ} (hj : j < 8) (i : Fin 39) (p : Places) (hp : w.x = p.1) :
    slot w.low (39*j+i.val) ≤
      candidate (frame16 (w.g/560)) (rate w.g (lane i) p 0 (j+1)) w.b 0 (j+1) w.witness := by
  have hi : 39*j+i.val < width := by unfold width;omega
  simp only [lower,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,hp] at hl
  obtain ⟨⟨⟨⟨⟨hd,hz⟩,hn⟩,hs⟩,hD⟩,ho⟩ := hl
  let P := rate w.g (lane i) p 0 (j+1)
  let F := frame16 (w.g/560)
  let x := base F w.b 0 (j+1) w.witness
  let f := item w.g p.1 w.b T w.witness
  have hm (z : Grid) (hz' : z ∈ Local25.cells25 w.g) : f z ∈ (Local25.cells25 w.g).map f :=
    List.mem_map.mpr ⟨z,hz',rfl⟩
  have hz0 (z : Grid) (hz' : z ∈ Local25.cells25 w.g) :
      slot (before (f z)) (39*j+i.val) = P z (x z) ∧
      slot (after (f z)) (39*j+i.val) = P z (x z + 1*(j+2)) := by
    have he := item_eq h ht hj p w.b w.witness z hz' i
    have hr := small_slots (hs (f z) (hm z hz')) hi
    exact ⟨hr.1.1.trans he.1,hr.2.1.trans he.2⟩
  have hv : value F P x =
      ((Local25.cells25 w.g).map (fun z => slot (before (f z)) (39*j+i.val))).sum := by
    unfold value
    change ∑ z ∈ (frame16 (w.g/560)).active, P z (x z) = _
    rw [← Local25.cells_set,List.sum_toFinset _ hd]
    exact congrArg List.sum (List.map_congr_left fun z hz' => (hz0 z hz').1.symm)
  have he := slot_lower hi hn hs (hm w.cell hz) hD ho
  rw [List.map_map] at he
  change slot w.low (39*j+i.val) + slot (before (f w.cell)) (39*j+i.val) ≤
    ((Local25.cells25 w.g).map (fun z => slot (before (f z)) (39*j+i.val))).sum +
      slot (after (f w.cell)) (39*j+i.val) at he
  rw [← hv,(hz0 w.cell hz).1,(hz0 w.cell hz).2] at he
  have hcell : w.cell ∈ F.active := by
    have hh := List.mem_toFinset.mpr hz
    rw [Local25.cells_set] at hh
    exact hh
  have hh : P w.cell (x w.cell + 1*(j+2)) - P w.cell (x w.cell) ≤ gain F P x (1*(j+2)) :=
    Finset.le_sup (f:=jump P x (1*(j+2))) hcell
  change _ ≤ value F P x + gain F P x (1*(j+2))
  omega

end
end Vertical27
#print axioms Vertical27.point
#print axioms Vertical27.floor_bound
