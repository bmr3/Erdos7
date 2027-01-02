import AllSources26
/-! The geometric comparison can be inserted at index 34 while retaining
    the other 39 comparisons and the high charge as explicit obligations. -/
namespace OddCoverTail26
open OddCoverTotals25 OddCoverLater25 OddCoverPacked
open OddCoverReserve
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option Elab.async false

attribute [local irreducible] rowsMiddle site peak rates midEntry
theorem insert_one (v i : ℕ) (fs : List OddCoverTotals25.Price) (ws : List ℕ)
    (hi : i < fs.length) (hw : i < ws.length)
    (h : covers v (fs.eraseIdx i) (ws.eraseIdx i))
    (ht : ∀ k < 280, ((fs[i]?).getD (fun _ => 0)) k ≤ slot (clean ((ws[i]?).getD 0)) v) :
    covers v fs ws := by
  induction i generalizing fs ws with
  | zero =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      cases ws with
      | nil => contradiction
      | cons w ws => exact ⟨ht,h⟩
  | succ i ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        change covers v (f :: fs.eraseIdx i) (w :: ws.eraseIdx i) at h
        rw [covers] at h
        exact ⟨h.1,ih fs ws (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hw) h.2 ht⟩

def Remaining (g j : ℕ) (F : Geometry) (r : Certificate) (v : ℕ) :=
  covers v ((body g j F).eraseIdx 34) ((r.parts.take 40).eraseIdx 34) ∧
    peak g F.highT ≤ high r v

theorem bpos (xs : List (Fin 39)) (i : ℕ) (h : xs[i]? = some 33)
    (f : OddCoverTotals25.Price) (g : Fin 39 → OddCoverTotals25.Price) :
    (f :: xs.map g)[i+1]? = some (g 33) := by
  rw [List.getElem?_cons_succ,List.getElem?_map,h,Option.map_some]

theorem pos_33 : (List.finRange 39)[33]? = some 33 := by
  rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
  rfl

theorem body_pos (g j : ℕ) (F : Geometry) :
    (body g j F)[34]? = some (rates g (F.mid 33)) :=
  bpos (List.finRange 39) 33 pos_33 (fun _ => rates g F.low j) (fun i => rates g (F.mid i))

theorem body_len (g j : ℕ) (F : Geometry) : 34 < (body g j F).length := by
  simp only [body,List.length_cons,List.length_map,List.length_finRange]
  decide

theorem restore_price (fs : List OddCoverTotals25.Price) (f : OddCoverTotals25.Price)
    (ws : List ℕ) (v i : ℕ) (hi : i < 40) (hlen : i < fs.length) (hl : ws.length = 41)
    (hpos : fs[i]? = some f)
    (ht : worst f ≤ slot (clean ((ws[i]?).getD 0)) v)
    (h : covers v (fs.eraseIdx i) ((ws.take 40).eraseIdx i)) :
    covers v fs (ws.take 40) := by
  refine insert_one v i fs (ws.take 40) hlen ?_ h ?_
  · rw [List.length_take,hl]; exact hi
  · intro k hh
    rw [hpos,Option.getD_some,List.getElem?_take_of_lt hi]
    exact (worst_le _ _).mp ht k hh

theorem put_back (g j v : ℕ) (F : Geometry) (r : Certificate)
    (hl : r.parts.length = 41)
    (ht : peak g (F.mid 33) ≤ slot (clean ((r.parts[34]?).getD 0)) v)
    (h : Remaining g j F r v) :
    covers v (body g j F) (r.parts.take 40) :=
  restore_price (body g j F) (rates g (F.mid 33)) r.parts v 34 (by decide)
    (body_len g j F) hl (body_pos g j F) ((worst_rates g (F.mid 33)).le.trans ht) h.1

theorem restore {g j v : ℕ} {r : Certificate} {e : Entry} (hg : Good false e r)
    (hl : r.parts.length = 41) (hv : v < 140)
    (ht : peak g ((site e v).mid 33) ≤ slot (clean ((r.parts[34]?).getD 0)) v)
    (h : Remaining g j (site e v) r v) :
    localFits g j (site e v) r v :=
  insert_tail hg hl g j v hv ⟨put_back g j v _ r hl ht h,h.2⟩

end
end OddCoverTail26
#print axioms OddCoverTail26.restore
