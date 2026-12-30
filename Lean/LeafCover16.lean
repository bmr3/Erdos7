import LeafScan16

/-! Each reported upper ratio that passes a comparison is used only at
the marks covered by that particular record. The row index also locates
the previously checked rule and reserve. -/
namespace OddCoverSecondary
open OddCoverTerminal OddCoverReserve OddCoverWords
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def Attached (r : Record) (e : Entry) (w : ℕ) : Prop :=
  ∃ n : ℕ, (projectionRows[n]? = some r ∧ ProjectionReserve13.entries[n]? = some e ∧
              ProjectionRows12.data[n]? = some w) ∨
           (terminalRows[n]? = some r ∧ TerminalReserve13.entries[n]? = some e ∧
              TerminalRows12.data[n]? = some w)

structure Chosen (j h l i : ℕ) (r : Record) (e : Entry) (w : ℕ) : Prop where
  link : Attached r e w
  checked : r.ok i = true
  first : r.j = j
  hor : r.h = 17 ∨ r.h = h
  ver : r.l = 17 ∨ r.l = l
  extra : r.i = 280 ∨ r.i = i
  stage : r.h = 17 → r.l = 17
  same : e.shape = 2 ∧ e.xi7 = r.j ∧ e.first = 47 ∧ e.h = r.h ∧ e.l = r.l ∧ e.extra = r.i
  valid : Valid e w
  member : w ∈ OddCoverAudit.rows

lemma projection_picked (q : Bool) (h l : ℕ) (i : Fin 280) :
    ∃ r e w, Chosen (if q then 151 else 11) h l i.val r e w := by
  have hc := scanned (projection_scan q) _ i.isLt
  obtain ⟨e,w,he,hw,hm,hs,hj,hv,hx,hy,hi,hk,_⟩ := projection q i
  unfold projCheck at hc
  split at hc
  · contradiction
  · next r hr =>
    simp only [Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨rj,rh⟩,rl⟩,ri⟩,ho⟩ := hc
    refine ⟨r,e,w,⟨_,Or.inl ⟨hr,he,hw⟩⟩,ho,rj,.inl rh,.inl rl,?_,fun _ => rl,
      ⟨hs,hj.trans rj.symm,hv,hx.trans rh.symm,hy.trans rl.symm,hi.trans ri.symm⟩,hk,?_⟩
    · rw [ri,prTag]
      split <;> simp
    · simp only [OddCoverAudit.rows,List.mem_append,hm,true_or,or_true]

lemma unchanged (r : Record) {i t : ℕ} (h : t = i ∨ t = 280) (ho : r.ok t = true) :
    r.ok i = true := by
  rcases h with rfl|rfl
  · exact ho
  · simp only [Record.ok,decide_eq_true_eq] at ho ⊢
    have ha : r.arity = 1 := ho.2.1.resolve_right (by omega)
    simp only [Record.ratio,ha,if_true,true_or] at ho ⊢
    exact ho

lemma terminal_picked (h l : Fin 16) (i : Fin 280) :
    ∃ r e w, Chosen 207 h.val l.val i.val r e w := by
  let a := observed h.val l.val i.val
  have hv : a.h = h.val := by simp [a,observed]; split <;> simp_all
  have hy : a.l = 17 ∨ a.l = l.val := by unfold a observed;split <;> simp
  have hi : a.i = i.val ∨ a.i = 280 := by unfold a observed;split_ifs <;> simp
  have he : a.extra = 280 ∨ a.extra = i.val := by
    unfold Leaf.extra
    split
    · exact hi.symm
    · exact Or.inl rfl
  obtain ⟨hb,hc⟩ := classification h.isLt l.isLt i.isLt
  have ht : termCheck a = true := by
    have hh := scanned terminal_scan _ hb
    rw [hc] at hh
    exact hh
  obtain ⟨e,w,ee,ew,em,es,ej,ev,eh,el,ei,ek,_⟩ := assignment h l i
  unfold termCheck at ht
  split at ht
  · contradiction
  · next r hr =>
    simp only [Bool.and_eq_true,beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨rj,rh⟩,rl⟩,ri⟩,ho⟩ := ht
    refine ⟨r,e,w,⟨a.slot,Or.inr ⟨hr,ee,ew⟩⟩,unchanged r hi ho,rj,.inr (rh.trans hv),
      rl.symm ▸ hy,ri.symm ▸ he,?_,⟨es,ej.trans rj.symm,ev,
        eh.trans rh.symm,el.trans rl.symm,ei.trans ri.symm⟩,ek,?_⟩
    · intro hh
      have := rh.trans hv
      omega
    · simp only [OddCoverAudit.rows,List.mem_append,em,true_or,or_true]

theorem picked (j : ℕ) (hj : j = 11 ∨ j = 151 ∨ j = 207) (h l : Fin 16) (i : Fin 280) :
    ∃ r e w, Chosen j h.val l.val i.val r e w := by
  rcases hj with rfl|rfl|rfl
  · exact projection_picked false _ _ _
  · exact projection_picked true _ _ _
  · exact terminal_picked _ _ _

theorem covered (j : ℕ) (hj : j = 11 ∨ j = 151 ∨ j = 207) (h l : Fin 16) (i : Fin 280) :
    ∃ r ∈ projectionRows ++ terminalRows, r.j = j ∧ (r.h = 17 ∨ r.h = h.val) ∧
      (r.l = 17 ∨ r.l = l.val) ∧ (r.i = 280 ∨ r.i = i.val) ∧
      800000 ≤ r.minimum ∧ r.ratio i.val ≤ limit j ∧ r.ratio i.val ≤ 999999980 := by
  obtain ⟨r,e,w,c⟩ := picked j hj h l i
  have ho := of_decide_eq_true c.checked
  have hr : r.ratio i.val ≤ limit j := c.first ▸ ho.2.2
  refine ⟨r,List.mem_append.mpr ?_,c.first,c.hor,c.ver,c.extra,ho.1,hr,hr.trans (limit_le _)⟩
  obtain ⟨n,hn⟩ := c.link
  exact hn.imp (fun h => List.mem_of_getElem? h.1) (fun h => List.mem_of_getElem? h.1)

end OddCoverSecondary
#print axioms OddCoverSecondary.picked
#print axioms OddCoverSecondary.covered
#check OddCoverSecondary.covered
