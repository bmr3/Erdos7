import SummaryScan16
/-! The length and the strict order are checked together, including at
chunk boundaries. No conclusion about the numeric estimates themselves
is assumed or inferred by this scan. -/
namespace OddCoverSummary
open OddCoverShape OddCoverReserve
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000

def digits (tag : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | m+1,z => z % radix tag :: digits tag m (z / radix tag)

def rows (tag : ℕ) : List Block → List ℕ
  | [] => []
  | (m,z)::bs => digits tag m z ++ rows tag bs

structure Valid (tag n lo hi : ℕ) (ws : List ℕ) : Prop where
  length : ws.length = n
  nodup : (ws.map idx).Nodup
  check : ∀ w ∈ ws, lo ≤ code w ∧ code w < hi ∧ accepted tag w = true

lemma check_digits (tag m z lo hi : ℕ) (h : scan tag m z lo hi = true) :
    Valid tag m lo hi (digits tag m z) := by
  induction m generalizing z lo with
  | zero => simp only [digits]; exact ⟨rfl,by simp,by simp⟩
  | succ m ih =>
    let w := z % radix tag
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    have tail := ih _ _ h.2
    have hu : ∀ a ∈ digits tag m (z / radix tag), code w < code a := fun a ha =>
      (tail.check _ ha).1
    have step : code w < hi := by
      cases m with
      | zero =>
        have he := h.2
        simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at he
        exact he.2
      | succ m =>
        have hm : (z / radix tag) % radix tag ∈ digits tag (m+1) (z / radix tag) :=
          by simp [digits]
        exact (hu _ hm).trans (tail.check _ hm).2.1
    rw [digits]
    refine ⟨by simp [tail.length],?_,?_⟩
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨fun he => ?_,tail.nodup⟩
      obtain ⟨a,ha,he⟩ := List.mem_map.mp he
      have ec : code a = code w := (serial_idx a).symm.trans
        ((congrArg serial16 he).trans (serial_idx w))
      exact (hu _ ha).ne ec.symm
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨h.1.1,step,h.1.2⟩
      · exact ⟨h.1.1.trans (hu _ hx).le,(tail.check x hx).2⟩

lemma check_rows (tag hi n : ℕ) (bs : List Block) (h : verify tag hi n bs = true) :
    Valid tag n (bound tag hi bs) hi (rows tag bs) := by
  induction bs generalizing n with
  | nil =>
    have hn : n = 0 := by simpa [verify] using h
    exact ⟨hn.symm,by simp [rows],by simp [rows]⟩
  | cons p bs ih =>
    obtain ⟨m,z⟩ := p
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    have head := check_digits _ _ _ _ _ h.1.2
    have tail := ih _ h.2
    have hb : bound tag hi bs ≤ hi := by
      cases bs with
      | nil => exact le_rfl
      | cons t ts =>
        obtain ⟨l,y⟩ := t
        have ht := h.2
        simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ht
        cases l with
        | zero =>
          have hz := ht.1.2
          simp only [scan,Bool.and_eq_true,beq_iff_eq] at hz
          simp [bound,hz.1,code]
        | succ l =>
          have hm : y % radix tag ∈ rows tag ((l+1,y)::ts) := by simp [rows,digits]
          exact (tail.check _ hm).2.1.le
    have hl : code (z % radix tag) ≤ bound tag hi bs := by
      cases m with
      | zero =>
        have hz := h.1.2
        simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at hz
        exact hz.2
      | succ m =>
        have hm : z % radix tag ∈ digits tag (m+1) z := by simp [digits]
        exact (head.check _ hm).2.1.le
    rw [rows,bound]
    refine ⟨by rw [List.length_append,head.length,tail.length,Nat.add_sub_of_le h.1.1],?_,?_⟩
    · rw [List.map_append,List.nodup_append]
      refine ⟨head.nodup,tail.nodup,?_⟩
      intro i h1 j h2 hj
      subst j
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h1
      obtain ⟨y,hy,he⟩ := List.mem_map.mp h2
      have ec := congrArg serial16 he
      rw [serial_idx,serial_idx] at ec
      exact (not_le_of_gt (head.check x hx).2.1) (ec ▸ (tail.check y hy).1)
    · intro w hw
      rcases List.mem_append.mp hw with hw|hw
      · obtain ⟨ha,hd,he⟩ := head.check _ hw
        exact ⟨ha,hd.trans_le hb,he⟩
      · exact ⟨hl.trans (tail.check _ hw).1,(tail.check _ hw).2⟩

lemma merge {tag n m lo mid hi : ℕ} {ws ts : List ℕ}
    (h : Valid tag n lo mid ws) (g : Valid tag m mid hi ts)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    Valid tag (n+m) lo hi (ws ++ ts) := by
  refine ⟨by rw [List.length_append,h.length,g.length],?_,?_⟩
  · rw [List.map_append,List.nodup_append]
    refine ⟨h.nodup,g.nodup,?_⟩
    intro i h1 j h2 he
    subst j
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h1
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h2
    have ec := congrArg serial16 he
    rw [serial_idx,serial_idx] at ec
    exact (not_le_of_gt (h.check x hx).2.1) (ec ▸ (g.check y hy).1)
  · intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · obtain ⟨ha,hd,he⟩ := h.check _ hw
      exact ⟨ha,hd.trans_le h2,he⟩
    · exact ⟨h1.trans (g.check _ hw).1,(g.check _ hw).2⟩

lemma block_ok (tag hi n lo : ℕ) (bs : List Block)
    (h : verify tag hi n bs = true) (hl : bound tag hi bs = lo) :
    Valid tag n lo hi (rows tag bs) := hl ▸ check_rows tag hi n bs h

end OddCoverSummary
#print axioms OddCoverSummary.check_rows
