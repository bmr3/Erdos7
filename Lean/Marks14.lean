import Pool14

/-!
# Simultaneous spatial marks for each seven-coordinate cofactor

For a fixed cofactor, assign each pair of first depths a single active cell.
Every anchor hitting the active grid agrees on all coordinates determined
by those depths. The four leading marks are encoded in 280 positions.
-/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

abbrev Tail7 := Fin 7 → ℕ
abbrev Quad := Fin 2 × Row × VertY

/-- The first index of a cofactor corresponds to the prime 7. -/
def tail7 {n : ℕ} (d : Table n) (k : Fin n) : Tail7 :=
  fun i => d k ⟨i.val+2,by omega⟩

def quadCode : Quad ≃ Fin 280 :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) vertexCode).trans
    (finProdFinEquiv (m:=2) (n:=140))

lemma quadCode_val (u : Fin 2) (r : Row) (c : Col) (b : Block) :
    (quadCode (u,r,c,b)).val = 140*u.val + 28*r.val + 7*c.val + b.val := by
  simp [quadCode,vertexCode,finProdFinEquiv]; omega

lemma quadCode_decode (u : Fin 2) (r : Row) (c : Col) (b : Block) :
    let q := (quadCode (u,r,c,b)).val
    q/140 = u.val ∧ q/28%5 = r.val ∧ q/7%4 = c.val ∧ q%7 = b.val := by
  rw [quadCode_val]
  dsimp only
  omega

variable {n : ℕ} {F : Frame} {d t : Table n} {w : Tail7}

lemma label_inj (hi : Function.Injective d) {k l : Fin n}
    (h : tail7 d k = tail7 d l) (hx : d k 0 = d l 0) (hy : d k 1 = d l 1) : k = l := by
  apply hi
  funext i
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i.val by omega) with rfl|rfl|h'
  · exact hx
  · exact hy
  · let j : Fin 7 := ⟨i.val-2,by omega⟩
    have he : (⟨j.val+2,by omega⟩ : Fin 9) = i := Fin.ext (Nat.sub_add_cancel h')
    have hh := congrFun h j
    simp only [tail7,he] at hh
    exact hh

def AtLabel (F : Frame) (d t : Table n) (w : Tail7) (i j : ℕ) (z : Grid) : Prop :=
  ∃ (k : Fin n) (u v : ℕ), tail7 d k = w ∧ d k 0 = i ∧ d k 1 = j ∧
    u % 9 = F.row z.1 ∧ v % 5 = F.col z.2 ∧ Anchor d t u v k

structure Agrees (F : Frame) (i j : ℕ) (z y : Grid) : Prop where
  side : 1 ≤ i → branch z.1 = branch y.1
  row : 2 ≤ i → z.1 = y.1
  col : 1 ≤ j → z.2 = y.2

lemma Agrees.block {i j : ℕ} {z y : Grid} (h : Agrees F i j z y)
    (hx : 1 ≤ i) (hy : 1 ≤ j) : F.block z = F.block y := by
  unfold Frame.block
  rw [h.side hx,h.col hy]

lemma Agrees.cell {i j : ℕ} {z y : Grid} (h : Agrees F i j z y)
    (hx : 2 ≤ i) (hy : 1 ≤ j) : z = y := Prod.ext (h.row hx) (h.col hy)

theorem label_agrees (hi : Function.Injective d) {i j : ℕ} {z y : Grid}
    (h : AtLabel F d t w i j z) (h' : AtLabel F d t w i j y) :
    Agrees F i j z y := by
  obtain ⟨k,u,v,ht,hx,hy,hu,hv,hk⟩ := h
  obtain ⟨l,u',v',ht',hx',hy',hu',hv',hl⟩ := h'
  have he : k = l := label_inj hi (ht.trans ht'.symm)
    (hx.trans hx'.symm) (hy.trans hy'.symm)
  subst l
  have h3 : u ≡ u' [MOD 3^i] := hx ▸ hk.1.trans hl.1.symm
  have h5 : v ≡ v' [MOD 5^j] := hy ▸ hk.2.trans hl.2.symm
  constructor
  · intro a
    have hs : u % 3 = u' % 3 := h3.of_dvd (show 3^1 ∣ 3^i from pow_dvd_pow 3 a)
    apply (F.branches _ _).mp
    rw [← hu,← hu']
    omega
  · intro a
    apply F.row_inj
    rw [← hu,← hu']
    exact h3.of_dvd (show 3^2 ∣ 3^i from pow_dvd_pow 3 a)
  · intro a
    apply F.col_inj
    rw [← hv,← hv']
    exact h5.of_dvd (show 5^1 ∣ 5^j from pow_dvd_pow 5 a)

structure CofactorMarks (F : Frame) (d t : Table n) (w : Tail7) where
  atDepth : ℕ → ℕ → Grid
  active : ∀ i j, atDepth i j ∈ F.active
  agrees : ∀ i j z, z ∈ F.active → AtLabel F d t w i j z → Agrees F i j (atDepth i j) z

theorem cofactor_marks (F : Frame) (d t : Table n) (hi : Function.Injective d) (w : Tail7) :
    Nonempty (CofactorMarks F d t w) := by
  have hp : 0 < F.active.card := by
    rw [Frame.active,form_size _ _ _ F.form]
    split <;> decide
  obtain ⟨y,hy⟩ := card_pos.mp hp
  have pick (i j : ℕ) : ∃ q ∈ F.active, ∀ z ∈ F.active,
      AtLabel F d t w i j z → Agrees F i j q z := by
    by_cases h : ∃ z ∈ F.active, AtLabel F d t w i j z
    · obtain ⟨z,hz,hh⟩ := h
      exact ⟨z,hz,fun _ _ h' => label_agrees hi hh h'⟩
    · exact ⟨y,hy,fun z hz h' => False.elim (h ⟨z,hz,h'⟩)⟩
  choose q hq h using pick
  exact ⟨⟨q,hq,h⟩⟩

def CofactorMarks.quad (A : CofactorMarks F d t w) : Quad :=
  (branch (A.atDepth 1 0).1,(A.atDepth 2 0).1,(A.atDepth 0 1).2,F.block (A.atDepth 1 1))

def CofactorMarks.code (A : CofactorMarks F d t w) : Fin 280 := quadCode A.quad

def Lead (F : Frame) (q : Quad) (i j : ℕ) (z : Grid) : Prop :=
  (i = 1 → j = 0 → q.1 = branch z.1) ∧
  (i = 2 → j = 0 → q.2.1 = z.1) ∧
  (i = 0 → j = 1 → q.2.2.1 = z.2) ∧
  (i = 1 → j = 1 → q.2.2.2 = F.block z)

theorem CofactorMarks.lead (A : CofactorMarks F d t w) {z : Grid} (hz : z ∈ F.active)
    {i j : ℕ} (h : AtLabel F d t w i j z) : Lead F A.quad i j z := by
  have ha := A.agrees i j z hz h
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl rfl
    exact ha.side le_rfl
  · rintro rfl rfl
    exact ha.row le_rfl
  · rintro rfl rfl
    exact ha.col le_rfl
  · rintro rfl rfl
    exact ha.block le_rfl le_rfl

theorem CofactorMarks.leading_marks (A : CofactorMarks F d t w)
    {a b s : ℕ} {z : Grid} (hz : z ∈ F.active)
    {p : Point} (hp : p ∈ X a s d t F z ×ˢ Y b s d t F z)
    {k : Fin n} (hk : tail7 d k = w) (hv : Anchor d t p.1 p.2 k) :
    Lead F (quadCode.symm A.code) (d k 0) (d k 1) z := by
  obtain ⟨hu,hy⟩ := mem_product.mp hp
  rw [CofactorMarks.code,Equiv.symm_apply_apply]
  exact A.lead hz ⟨k,_,_,hk,rfl,rfl,(mem_filter.mp hu).2.1,(mem_filter.mp hy).2.1,hv⟩

end
end OddCoverShape
#print axioms OddCoverShape.cofactor_marks
#print axioms OddCoverShape.CofactorMarks.leading_marks
