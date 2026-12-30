import ScanLink17
namespace OddCoverPacked
open OddCoverSummary
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 3360
set_option Elab.async false

/-- One bit per (shape, code of 7, discount flag), verified below. -/
def groupsMask : ℕ := 0x2aaa2a28a8a0001a952a14a850002a9515145450000000000000000000000000000000155515145450001555151454500015551514545000000000000000002aaa28a8a150002aaa2864915000000000000000002aaa28a8915000000000000000001aaa28a851500019aa1454515000000000000000002aaa28a8a2a00000000000000000000000000000002aaa28a8a150002aaa28a85150002aaa2898a1500000000000000000000000000000002aa618545150002aaa18a852a0002aaa28a8a2a0000000000000000000000000000000000028a8205000000028a8105000000028a81050000000000000000000000000000000000028a4105000000028a8109000000028a8109000000000000000002a992a18a850002a992614a85000000000000000001995151454500000000000000000155515145450001555151454500000000000000000195515145450000000000000000000002a1828100000002a1824100000000000000000000029141410000000000000000000001514141000000015141410000000000000000000001914141

def members : ℕ → List ℕ
  | 0 => []
  | n+1 => if groupsMask.testBit n then n :: members n else members n

def groups17 := members 3360

lemma members_lt {i n : ℕ} (h : i ∈ members n) : i < n := by
  induction n with
  | zero => simp [members] at h
  | succ n ih =>
    rw [members] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · omega
      · exact (ih h).trans n.lt_succ_self
    · exact (ih h).trans n.lt_succ_self

lemma members_nodup (n : ℕ) : (members n).Nodup := by
  induction n with
  | zero => simp [members]
  | succ n ih =>
    rw [members]
    split
    · exact List.nodup_cons.mpr ⟨fun h => (Nat.lt_irrefl _ (members_lt h)),ih⟩
    · exact ih

theorem group_count : groups17.Nodup ∧ groups17.length = 504 :=
  ⟨members_nodup _,by decide +kernel⟩

def seen (x : ℕ) : Bool := groupsMask.testBit (tableKey x)

lemma mem_member {i n : ℕ} (hi : i < n) (h : groupsMask.testBit i = true) :
    i ∈ members n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [members]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
    · rw [if_pos h]
      exact List.mem_cons_self
    · split
      · exact List.mem_cons_of_mem _ (ih hi)
      · exact ih hi

lemma seen_mem {x : ℕ} (h : seen x = true) : tableKey x ∈ groups17 := by
  apply mem_member _ h
  by_contra! he
  have hu : groupsMask < 2^3360 := by decide +kernel
  have hx := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu
    (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) he))
  exact Bool.false_ne_true (hx.symm.trans h)

def Covered (xs : List ℕ) := ∀ x ∈ xs, tableKey x ∈ groups17

lemma covered_append {xs ys : List ℕ} (hx : Covered xs) (hy : Covered ys) : Covered (xs++ys) := by
  intro x h
  exact (List.mem_append.mp h).elim (hx x) (hy x)

def seenChunk : ℕ → ℕ → Bool
  | 0,_ => true
  | m+1,z => seen (z%524288000000000) && seenChunk m (z/524288000000000)

def seenList : List OddCoverSummary.Block → Bool
  | [] => true
  | (m,z)::xs => seenChunk m z && seenList xs

lemma covered_digits (m z : ℕ) (h : seenChunk m z = true) : Covered (digits 0 m z) := by
  induction m generalizing z with
  | zero => simp [Covered,digits]
  | succ n ih =>
    rw [seenChunk,Bool.and_eq_true] at h
    intro x hx
    rw [digits,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact seen_mem h.1
    · exact ih _ h.2 x hx

lemma covered_rows (xs : List OddCoverSummary.Block) (h : seenList xs = true) :
    Covered (rows 0 xs) := by
  induction xs with
  | nil => simp [Covered,rows]
  | cons q xs ih =>
    obtain ⟨m,z⟩ := q
    rw [seenList,Bool.and_eq_true] at h
    rw [rows]
    exact covered_append (covered_digits m z h.1) (ih h.2)

private theorem class0 : Covered (rows 0 coarse0) :=
  covered_rows _ (by decide +kernel)

private theorem class1 : Covered (rows 0 coarse1) :=
  covered_rows _ (by decide +kernel)

private theorem class2 : Covered (rows 0 coarse2) :=
  covered_rows _ (by decide +kernel)

private theorem class3 : Covered (rows 0 coarse3) :=
  covered_rows _ (by decide +kernel)

private theorem class4 : Covered (rows 0 coarse4) :=
  covered_rows _ (by decide +kernel)

private theorem class5 : Covered (rows 0 coarse5) :=
  covered_rows _ (by decide +kernel)

private theorem class6 : Covered (rows 0 coarse6) :=
  covered_rows _ (by decide +kernel)

private theorem class7 : Covered (rows 0 coarse7) :=
  covered_rows _ (by decide +kernel)

private theorem class8 : Covered (rows 0 coarse8) :=
  covered_rows _ (by decide +kernel)

private theorem class9 : Covered (rows 0 coarse9) :=
  covered_rows _ (by decide +kernel)

private theorem class10 : Covered (rows 0 coarse10) :=
  covered_rows _ (by decide +kernel)

private theorem class11 : Covered (rows 0 coarse11) :=
  covered_rows _ (by decide +kernel)

private theorem class12 : Covered (rows 0 coarse12) :=
  covered_rows _ (by decide +kernel)

private theorem class13 : Covered (rows 0 coarse13) :=
  covered_rows _ (by decide +kernel)

private theorem class14 : Covered (rows 0 coarse14) :=
  covered_rows _ (by decide +kernel)

private theorem class15 : Covered (rows 0 coarse15) :=
  covered_rows _ (by decide +kernel)

private theorem class16 : Covered (rows 0 coarse16) :=
  covered_rows _ (by decide +kernel)

private theorem class17 : Covered (rows 0 coarse17) :=
  covered_rows _ (by decide +kernel)

private theorem class18 : Covered (rows 0 coarse18) :=
  covered_rows _ (by decide +kernel)

private theorem class19 : Covered (rows 0 coarse19) :=
  covered_rows _ (by decide +kernel)

private theorem class20 : Covered (rows 0 coarse20) :=
  covered_rows _ (by decide +kernel)

private theorem class21 : Covered (rows 0 coarse21) :=
  covered_rows _ (by decide +kernel)

private theorem class22 : Covered (rows 0 coarse22) :=
  covered_rows _ (by decide +kernel)

private theorem class23 : Covered (rows 0 coarse23) :=
  covered_rows _ (by decide +kernel)

private theorem class24 : Covered (rows 0 coarse24) :=
  covered_rows _ (by decide +kernel)

private theorem class25 : Covered (rows 0 coarse25) :=
  covered_rows _ (by decide +kernel)

private theorem class26 : Covered (rows 0 coarse26) :=
  covered_rows _ (by decide +kernel)

private theorem class27 : Covered (rows 0 coarse27) :=
  covered_rows _ (by decide +kernel)

private theorem class28 : Covered (rows 0 coarse28) :=
  covered_rows _ (by decide +kernel)

private theorem class29 : Covered (rows 0 coarse29) :=
  covered_rows _ (by decide +kernel)

private theorem class30 : Covered (rows 0 coarse30) :=
  covered_rows _ (by decide +kernel)

private theorem class31 : Covered (rows 0 coarse31) :=
  covered_rows _ (by decide +kernel)

private theorem class32 : Covered (rows 0 coarse32) :=
  covered_rows _ (by decide +kernel)

private theorem class33 : Covered (rows 0 coarse33) :=
  covered_rows _ (by decide +kernel)

private theorem class34 : Covered (rows 0 coarse34) :=
  covered_rows _ (by decide +kernel)

private theorem class35 : Covered (rows 0 coarse35) :=
  covered_rows _ (by decide +kernel)

private theorem class36 : Covered (rows 0 coarse36) :=
  covered_rows _ (by decide +kernel)

private theorem class37 : Covered (rows 0 coarse37) :=
  covered_rows _ (by decide +kernel)

private theorem class38 : Covered (rows 0 coarse38) :=
  covered_rows _ (by decide +kernel)

private theorem class39 : Covered (rows 0 coarse39) :=
  covered_rows _ (by decide +kernel)

private theorem class40 : Covered (rows 0 coarse40) :=
  covered_rows _ (by decide +kernel)

theorem groups_complete : Covered coarseRows :=
  (covered_append (covered_append (covered_append (covered_append (covered_append class0
    class1)
    (covered_append class2
    (covered_append class3
    class4)))
    (covered_append (covered_append class5
    class6)
    (covered_append class7
    (covered_append class8
    class9))))
    (covered_append (covered_append (covered_append class10
    class11)
    (covered_append class12
    (covered_append class13
    class14)))
    (covered_append (covered_append class15
    class16)
    (covered_append class17
    (covered_append class18
    class19)))))
    (covered_append (covered_append (covered_append (covered_append class20
    class21)
    (covered_append class22
    (covered_append class23
    class24)))
    (covered_append (covered_append class25
    class26)
    (covered_append class27
    (covered_append class28
    class29))))
    (covered_append (covered_append (covered_append class30
    class31)
    (covered_append class32
    (covered_append class33
    class34)))
    (covered_append (covered_append class35
    (covered_append class36
    class37))
    (covered_append class38
    (covered_append class39
    class40))))))

end OddCoverPacked
#print axioms OddCoverPacked.group_count
#print axioms OddCoverPacked.groups_complete
