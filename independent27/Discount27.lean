import Mathlib.Tactic.FinCases
import HighRefined27
import Repair27
import High27x0
import High27x1
import High27x2
import High27x3
import High27x4
import High27x5
import High27x6
import High27x7

namespace High27
open OddCoverShape OddCoverGroups OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26
set_option maxHeartbeats 7000000
set_option maxRecDepth 55000
set_option Elab.async false
attribute [local irreducible] rowsLeaf terminal amount limit high tasks part verify

lemma zipExists {es : List Entry} {rs : List Certificate}
    (h : rs.map leafGroup = es.map terminalId) {e : Entry} (he : e ∈ es) :
    ∃ r ∈ rs, leafGroup r = terminalId e ∧ (e,r) ∈ es.zip rs := by
  induction es generalizing rs with
  | nil => contradiction
  | cons x xs ih =>
    cases rs with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      rcases List.mem_cons.mp he with rfl|ht
      · exact ⟨y,List.mem_cons_self,h.1,by simp⟩
      · obtain ⟨r,hr,hid,hm⟩ := ih h.2 ht
        exact ⟨r,List.mem_cons_of_mem _ hr,hid,by simp [hm]⟩

lemma pieces (j : Fin 8) : (part j.val).all verify = true := by
  fin_cases j
  · exact passed0
  · exact passed1
  · exact passed2
  · exact passed3
  · exact passed4
  · exact passed5
  · exact passed6
  · exact passed7

lemma task_mem {e : Entry} {r : Certificate} {v : ℕ} (hv : v < 140)
    (hz : (e,r) ∈ terminal.zip rowsLeaf) (vis : hiddenCode e r.columns.length = false) :
    (e,r,v) ∈ tasks := by
  unfold tasks
  refine List.mem_flatMap.mpr ⟨(e,r),hz,?_⟩
  simp only [vis,Bool.false_eq_true,if_false]
  exact List.mem_map.mpr ⟨v,List.mem_range.mpr hv,rfl⟩

lemma task_ok {w : Entry × Certificate × ℕ} (hm : w ∈ tasks) : verify w = true := by
  have h := pieces ⟨w.2.2%8,Nat.mod_lt _ (by decide)⟩
  unfold part at h
  exact List.all_eq_true.mp h w (List.mem_filter.mpr ⟨hm,by simp⟩)

lemma todo_ok {e : Entry} {r : Certificate} {k v : ℕ} {p : ℕ × Option ℕ}
    (hk : k < r.columns.length) (hp : r.columns[k]? = some p)
    (hl : amount r v + high r v > limit p v) (hw : verify (e,r,v) = true) :
    passes (decodeQ16 (secondCode e r.columns.length k)) (cells e v) Local25.marks
      (amount r v) (high r v) (limit p v) = true := by
  have ht : (secondCode e r.columns.length k,limit p v) ∈ todo e r v := by
    unfold todo
    refine List.mem_filterMap.mpr ⟨k,List.mem_range.mpr hk,?_⟩
    simp only [hp,Option.bind_some,if_pos hl]
  have hn : (todo e r v).isEmpty = false := by
    cases h : todo e r v with
    | nil => rw [h] at ht;contradiction
    | cons _ _ => rfl
  simp only [verify,row,hn,Bool.false_eq_true,if_false,List.all_eq_true] at hw
  exact hw (secondCode e r.columns.length k,limit p v) ht

theorem paid : Repair27.Budget := by
  intro e he r hr hid k hk p hp v hv vis hl
  obtain ⟨s,hs,hsid,hz⟩ := zipExists exact_groups he
  have hsr := List.inj_on_of_nodup_map leaf_ids hs hr (hsid.trans hid.symm)
  subst s
  have hw := todo_ok hk hp hl (task_ok (task_mem hv hz vis))
  have he' := (of_decide_eq_true (List.all_eq_true.mp limits e he)).1
  exact High27.valid he' v (decodeQ16 (secondCode e r.columns.length k)) hw
end High27
#print axioms High27.paid
