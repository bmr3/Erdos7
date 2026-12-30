import Geometry13

/-!
# Six normalized shapes from arbitrary depth and target tables

Choose the small pure anchor marks, or use harmless fictitious marks.
Embed a normalized set of 16 or 17 cells into (ℤ/9) × (ℤ/5), preserving
the two branch classes modulo 3. Every point of the cells avoids all
pure classes of moduli 3, 9, 5, 15, and 45 simultaneously.
-/
namespace OddCoverShape
open Finset OddCoverMixed OddCoverLive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {d t : Table n}

abbrev Row := Fin 5
abbrev Col := Fin 4
abbrev Grid := Row × Col

def branch (i : Row) : Fin 2 := if i.val < 2 then 0 else 1
def rowRep (i : Row) : Row := if i.val < 2 then 0 else 2
def colRep (j : Col) : Col := if j = 0 then 0 else 1

def forms : Finset (Fin 2 × Row × Col) :=
  {(0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1)}

def cells (b : Fin 2) (r : Row) (c : Col) : Finset Grid :=
  univ.filter fun z => (branch z.1,z.2) ≠ (b,0) ∧ z ≠ (r,c)

theorem form_size : ∀ b r c, (b,r,c) ∈ forms →
    (cells b r c).card = if b = 0 then 17 else 16 := by decide +kernel

private theorem normalize : ∀ b r c, (branch r,c) ≠ (b,0) →
    (b,rowRep r,colRep c) ∈ forms := by decide +kernel

private theorem row_swap : ∀ r i, branch (Equiv.swap r (rowRep r) i) = branch i :=
  by decide +kernel

private theorem col_swap : ∀ c, Equiv.swap c (colRep c) 0 = 0 :=
  by decide +kernel

/-- The original 3 and 9 marks are u and v. Pick a two-row branch with
the 9 mark removed, or remove any row if that mark was outside. -/
def baseR (u : Fin 3) (v : Fin 9) (i : Row) : ℕ :=
  let a := (u.val+1) % 3
  let b := (u.val+2) % 3
  if i.val < 2 then
    (if v.val % 3 = b then b else a) + 3*((v.val/3 + 1 + i.val) % 3)
  else (if v.val % 3 = b then a else b) + 3*(i.val-2)

def baseC (w : Fin 5) (j : Col) : ℕ := (w.val + 1 + j.val) % 5

private theorem baseR_props : ∀ u v i,
    baseR u v i < 9 ∧ baseR u v i % 3 ≠ u.val ∧ baseR u v i ≠ v.val :=
  by decide +kernel

private theorem baseR_pair : ∀ u v i j,
    (baseR u v i = baseR u v j → i = j) ∧
    (baseR u v i % 3 = baseR u v j % 3 ↔ branch i = branch j) :=
  by decide +kernel

private theorem baseC_props : ∀ w j,
    baseC w j < 5 ∧ baseC w j ≠ w.val ∧ ∀ k, baseC w j = baseC w k → j = k :=
  by decide +kernel

private lemma locate {I : Type} [Inhabited I] (f : I → ℕ)
    (hi : Function.Injective f) (a : ℕ) : ∃ i, ∀ j, f j = a → j = i := by
  by_cases h : ∃ i, f i = a
  · obtain ⟨i,hi'⟩ := h
    exact ⟨i,fun j hj => hi (hj.trans hi'.symm)⟩
  · exact ⟨default,fun j hj => False.elim (h ⟨j,hj⟩)⟩

structure Frame where
  b : Fin 2
  r : Row
  c : Col
  form : (b,r,c) ∈ forms
  row : Row → ℕ
  col : Col → ℕ
  row_lt : ∀ i, row i < 9
  col_lt : ∀ j, col j < 5
  row_inj : Function.Injective row
  col_inj : Function.Injective col
  branches : ∀ i j, row i % 3 = row j % 3 ↔ branch i = branch j

abbrev Frame.active (F : Frame) := cells F.b F.r F.c

def Avoids (F : Frame) (u : Fin 3) (v : Fin 9) (w : Fin 5)
    (x y : Point) : Prop :=
  ∀ z ∈ F.active,
    F.row z.1 % 3 ≠ u.val ∧ F.row z.1 ≠ v.val ∧ F.col z.2 ≠ w.val ∧
    (F.row z.1 % 3,F.col z.2) ≠ x ∧ (F.row z.1,F.col z.2) ≠ y

theorem make_frame (u : Fin 3) (v : Fin 9) (w : Fin 5) (x y : Point) :
    ∃ F, Avoids F u v w x y := by
  let R := baseR u v
  have hinj : Function.Injective R := fun i j => (baseR_pair u v i j).1
  have hinj' : Function.Injective (baseC w) := fun j k => (baseC_props w j).2.2 k
  obtain ⟨j₀,hj₀⟩ := locate (baseC w) hinj' x.2
  let C := fun j => baseC w (Equiv.swap j₀ 0 j)
  have hcj : Function.Injective C := hinj'.comp (Equiv.swap j₀ 0).injective
  have hb : ∃ b : Fin 2, ∀ i, R i % 3 = x.1 → branch i = b := by
    by_cases he : ∃ i, R i % 3 = x.1
    · obtain ⟨k,hk⟩ := he
      exact ⟨branch k,fun i h => (baseR_pair u v i k).2.mp (h.trans hk.symm)⟩
    · exact ⟨0,fun i h => False.elim (he ⟨i,h⟩)⟩
  obtain ⟨b,hb⟩ := hb
  have block (i j) (h : (R i % 3,C j) = x) : (branch i,j) = (b,0) := by
    have h₀ := hj₀ (Equiv.swap j₀ 0 j) (congrArg Prod.snd h)
    have hj : j = 0 := (Equiv.swap j₀ 0).injective (h₀.trans (Equiv.swap_apply_right _ _).symm)
    exact Prod.ext (hb i (congrArg Prod.fst h)) hj
  obtain ⟨r,hr⟩ := locate R hinj y.1
  obtain ⟨c,hc⟩ := locate C hcj y.2
  have mark : ∃ r' c', (branch r',c') ≠ (b,(0:Col)) ∧
      ∀ i j, (R i,C j) = y → (branch i,j) ≠ (b,0) → (i,j) = (r',c') := by
    have e (i j) (h : (R i,C j) = y) : (i,j) = (r,c) :=
      Prod.ext (hr i (congrArg Prod.fst h)) (hc j (congrArg Prod.snd h))
    by_cases h : (branch r,c) = (b,0)
    · refine ⟨0,1,by simp,?_⟩
      intro i j hi hj
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e i j hi)
      exact False.elim (hj h)
    · exact ⟨r,c,h,fun i j hi _ => e i j hi⟩
  obtain ⟨r',c',hvalid,hmark⟩ := mark
  let P := Equiv.swap r' (rowRep r')
  let Q := Equiv.swap c' (colRep c')
  let F : Frame :=
    { b := b, r := rowRep r', c := colRep c', form := normalize b r' c' hvalid
      row := R ∘ P, col := C ∘ Q
      row_lt := fun i => (baseR_props u v (P i)).1
      col_lt := fun j => (baseC_props w (Equiv.swap j₀ 0 (Q j))).1
      row_inj := hinj.comp P.injective
      col_inj := hcj.comp Q.injective
      branches := fun i j => (baseR_pair u v (P i) (P j)).2.trans
        (by rw [show branch (P i) = _ from row_swap _ _, show branch (P j) = _ from row_swap _ _]) }
  refine ⟨F,?_⟩
  rintro ⟨i,j⟩ h
  have ht : (branch i,j) ≠ (b,0) ∧ (i,j) ≠ (rowRep r',colRep c') := (mem_filter.mp h).2
  have hskip : (branch (P i),Q j) ≠ (b,0) := by
    intro e
    apply ht.1
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact Prod.ext ((row_swap _ i).symm.trans e₁) (Q.injective (e₂.trans (col_swap _).symm))
  refine ⟨(baseR_props u v (P i)).2.1,(baseR_props u v (P i)).2.2,
    (baseC_props w (Equiv.swap j₀ 0 (Q j))).2.1,fun he => hskip (block _ _ he),?_⟩
  intro he
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (hmark (P i) (Q j) he hskip)
  exact ht.2 (Prod.ext (P.injective (e₁.trans (Equiv.swap_apply_right _ _).symm))
    (Q.injective (e₂.trans (Equiv.swap_apply_right _ _).symm)))

/-- Choose a possibly fictitious pair of marks for each pure depth pair. -/
theorem mark_table (d t : Table n) (hi : Function.Injective d) :
    ∃ M : ℕ → ℕ → Point, ∀ k, Pure d k →
      M (d k 0) (d k 1) = (t k 0,t k 1) := by
  let K i j := ∃ k, Pure d k ∧ d k 0 = i ∧ d k 1 = j
  let M i j := if h : K i j then (t h.choose 0,t h.choose 1) else (0,0)
  refine ⟨M,?_⟩
  intro k hp
  have h : K (d k 0) (d k 1) := ⟨k,hp,rfl,rfl⟩
  have he : h.choose = k := by
    apply hi
    funext i
    rcases (show i=0 ∨ i=1 ∨ 2 ≤ i.val by omega) with rfl|rfl|h'
    · exact h.choose_spec.2.1
    · exact h.choose_spec.2.2
    · exact (h.choose_spec.1 i h').trans (hp i h').symm
  simp only [M,dif_pos h,he]

def Clean (d t : Table n) (F : Frame) : Prop :=
  ∀ z ∈ F.active, ∀ u v : ℕ, u % 9 = F.row z.1 → v % 5 = F.col z.2 →
    ∀ k, Pure d k → Anchor d t u v k → 2 < d k 0 ∨ 1 < d k 1

/-- The six configurations apply to every table, including tables in which
some of the five initial marks are absent or redundant. -/
theorem six_forms (d t : Table n) (hi : Function.Injective d) (hn : ∀ k, d k ≠ 0) :
    ∃ F, Clean d t F := by
  obtain ⟨M,hM⟩ := mark_table d t hi
  obtain ⟨F,hF⟩ := make_frame
    ⟨(M 1 0).1 % 3, Nat.mod_lt _ (by decide)⟩
    ⟨(M 2 0).1 % 9, Nat.mod_lt _ (by decide)⟩
    ⟨(M 0 1).2 % 5, Nat.mod_lt _ (by decide)⟩
    ((M 1 1).1 % 3,(M 1 1).2 % 5) ((M 2 1).1 % 9,(M 2 1).2 % 5)
  refine ⟨F,?_⟩
  intro z hz u v hu hv k hp hk
  have hm := hM k hp
  have hx : u % (3^d k 0) = (M (d k 0) (d k 1)).1 % (3^d k 0) := by
    rw [hm]; exact hk.1
  have hy : v % (5^d k 1) = (M (d k 0) (d k 1)).2 % (5^d k 1) := by
    rw [hm]; exact hk.2
  have h3 : F.row z.1 % 3 = u % 3 := by rw [← hu]; omega
  obtain ⟨h3',h9,h5,h15,h45⟩ := hF z hz
  dsimp only at h3' h9 h5
  by_contra! low
  rcases (show d k 0 = 0 ∨ d k 0 = 1 ∨ d k 0 = 2 by omega) with a|a|a <;>
    rcases (show d k 1 = 0 ∨ d k 1 = 1 by omega) with b|b <;>
    rw [a,b] at hx hy
  · apply hn k
    funext i
    rcases (show i=0 ∨ i=1 ∨ 2 ≤ i.val by omega) with rfl|rfl|h'
    · exact a
    · exact b
    · exact hp i h'
  · exact h5 (hv.symm.trans hy)
  · exact h3' (h3.trans hx)
  · exact h15 (Prod.ext (h3.trans hx) (hv.symm.trans hy))
  · exact h9 (hu.symm.trans hx)
  · exact h45 (Prod.ext (hu.symm.trans hx) (hv.symm.trans hy))

def horizontal (s i j : ℕ) : Prop :=
  3 ≤ i ∧ (j = 0 ∨ (0 < s ∧ i = 3 ∧ j = 1))
def vertical (s i j : ℕ) : Prop :=
  2 ≤ j ∧ (i ≤ 1 ∨ (1 < s ∧ i = 2 ∧ j = 2))

def X (a s : ℕ) (d t : Table n) (F : Frame) (z : Grid) : Finset ℕ :=
  (range (3^(a+3))).filter fun u =>
    u % 9 = F.row z.1 ∧ ∀ k, Pure d k → horizontal s (d k 0) (d k 1) →
      ¬Anchor d t u (F.col z.2) k

def Y (b s : ℕ) (d t : Table n) (F : Frame) (z : Grid) : Finset ℕ :=
  (range (5^(b+2))).filter fun v =>
    v % 5 = F.col z.2 ∧ ∀ k, Pure d k → vertical s (d k 0) (d k 1) →
      ¬Anchor d t (F.row z.1) v k

def window (a b s : ℕ) (d t : Table n) (F : Frame) : Finset Point :=
  F.active.biUnion fun z => X a s d t F z ×ˢ Y b s d t F z

theorem prepared_window (a b s : ℕ) {F : Frame} (hf : Clean d t F) :
    Prepared d t a b s (window a b s d t F) := by
  constructor
  · intro p h
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp h
    exact mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hz).1).1,
      (mem_filter.mp (mem_product.mp hz).2).1⟩
  · rintro ⟨u,v⟩ h k hp hk
    obtain ⟨z,hm,hz⟩ := mem_biUnion.mp h
    obtain ⟨hu,hx⟩ := (mem_filter.mp (mem_product.mp hz).1).2
    obtain ⟨hv,hy⟩ := (mem_filter.mp (mem_product.mp hz).2).2
    change u % 9 = _ at hu
    change v % 5 = _ at hv
    have hh := hf z hm u v hu hv k hp hk
    have noX : ¬horizontal s (d k 0) (d k 1) := by
      intro hX
      apply hx k hp hX
      refine ⟨hk.1,?_⟩
      have hs : F.col z.2 ≡ v [MOD 5] := by
        rw [← hv]
        exact Nat.mod_mod _ _
      exact (hs.of_dvd (pow_dvd_pow 5 (show d k 1 ≤ 1 by unfold horizontal at hX; omega))).trans hk.2
    have noY : ¬vertical s (d k 0) (d k 1) := by
      intro hY
      apply hy k hp hY
      refine ⟨?_,hk.2⟩
      have hs : F.row z.1 ≡ u [MOD 9] := by
        rw [← hu]
        exact Nat.mod_mod _ _
      exact (hs.of_dvd (pow_dvd_pow 3 (show d k 0 ≤ 2 by unfold vertical at hY; omega))).trans hk.1
    unfold horizontal at noX
    unfold vertical at noY
    simp only [allowed, ne_eq, Prod.mk.injEq]
    omega

theorem geometry (a b s : ℕ) (d t : Table n) (hi : Function.Injective d)
    (hn : ∀ k, d k ≠ 0) :
    ∃ F : Frame, Clean d t F ∧ (F.active.card = 16 ∨ F.active.card = 17) ∧
      Prepared d t a b s (window a b s d t F) := by
  obtain ⟨F,hF⟩ := six_forms d t hi hn
  refine ⟨F,hF,?_,prepared_window a b s hF⟩
  rw [Frame.active,form_size F.b F.r F.c F.form]
  split <;> simp
end
end OddCoverShape
#print axioms OddCoverShape.make_frame
#print axioms OddCoverShape.six_forms
#print axioms OddCoverShape.prepared_window
#print axioms OddCoverShape.geometry
