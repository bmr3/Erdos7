import TailChecks21
namespace OddCoverTails21
open OddCoverPacked OddCoverAxes OddCoverShape OddCoverLive OddCoverGroups
  OddCoverSum21 OddCoverCorners21 OddCoverVectors OddCoverInteger
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
attribute [local irreducible] fees geo

def C (p : Cube) (x a m : ℕ) := (∀ i < 140, slot x i ≤ m) ∧ a ≤ slot x (index p)
variable {p : Cube} {x y a b m n k : ℕ}
lemma C.add (h : C p x a m) (e : C p y b n) (v : m+n < B) :
    C p (x+y) (a+b) (m+n) := by
  have u (i : ℕ) (hi : i < 140) : slot (x+y) i = slot x i + slot y i :=
    slot_add fun t ht => (Nat.add_le_add (h.1 _ (ht.trans_lt hi)) (e.1 _ (ht.trans_lt hi))).trans_lt v
  refine ⟨fun i hi => (u i hi).le.trans (Nat.add_le_add (h.1 _ hi) (e.1 _ hi)),?_⟩
  rw [u _ (position p)]
  exact Nat.add_le_add h.2 e.2

lemma C.mul (h : C p x a m) (hk : k ≤ n) (v : n*m < B) :
    C p (k*x) (k*a) (n*m) := by
  have u (i : ℕ) (hi : i < 140) : slot (k*x) i = k*slot x i :=
    slot_mul fun t ht => (Nat.mul_le_mul hk (h.1 _ (ht.trans_lt hi))).trans_lt v
  refine ⟨fun i hi => (u i hi).le.trans (Nat.mul_le_mul hk (h.1 _ hi)),?_⟩
  rw [u _ (position p)]
  exact Nat.mul_le_mul_left _ h.2

lemma combineN {f h : Bool → ℕ} (e : ∀ b, C p (f b) (h b) m) (hk : k ≤ 12)
    (v : m+12*m < B) : C p (mixN k f) (joinN k h) (m+12*m) :=
  (e true).add ((e false).mul hk (by omega)) v

lemma bounded {z : ℕ} (hv : z &&& fill m = z) (hm : m < B) (i : ℕ) (hi : i < 140) :
    slot z i ≤ m := by
  have h := congrArg (fun x => slot x i) hv
  dsimp only at h
  rw [slot_and,fill_slot hm hi] at h
  exact h ▸ (show slot z i &&& m ≤ m from Nat.and_le_right)

lemma change_slot (s d : ℕ) (hs : OddCoverPacked.Axis s d)
    {w : ℕ} (e : spread s d 0 w = w) (p q : Cube)
    (h : replaceAt s d 0 (index p) = replaceAt s d 0 (index q)) :
    slot w (index p) = slot w (index q) := by
  conv => lhs; rw [← e,slot_spread hs _ _ (position p),h]
  exact (slot_spread hs 0 w (position q)).symm.trans (congrArg (fun v => slot v (index q)) e)

variable (s : Fin 6) (d : Fin 2)
local notation "J" => 2*s.val+d.val

lemma projection (x y z : Bool) (l : ℕ) (hl : l < 6) :
    C p (field J x y z l)
      (filter3 (raw (OddCoverPrefix21.grid s.val) d l) x y z p) 63 := by
  have hv (i j k : Bool) := (Bool.and_eq_true_iff.mp (passed ⟨J,by omega⟩)).1
  have H (i j k : Bool) : valid J i j k l = true := by
    have h := hv i j k
    simp only [masks,List.all_eq_true] at h
    exact h i (by cases i <;> simp) j (by cases j <;> simp) k (by cases k <;> simp)
      l (List.mem_range.mpr hl)
  simp only [valid,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at H
  obtain ⟨⟨⟨⟨h1,h2⟩,hx⟩,hy⟩,hz⟩ := H x y z
  have h0 : geo J l &&& fill 63 = geo J l := by simpa only [field,Bool.not_true,Bool.toNat_false,Nat.mul_zero,Nat.zero_add] using (H true true true).1.1.1.1
  have hw := bounded h1 (by decide)
  refine ⟨hw,filter3_le.mpr ?_⟩
  intro r hr hc hb
  let w := field J x y z l
  have eq₁ : slot w (index r) = slot w (index (p.1,r.2)) := by
    rcases hx with e|e
    · rw [← hr e]
    exact change_slot 28 5 (by unfold OddCoverPacked.Axis;decide) e _ _ (by unfold replaceAt index;dsimp;omega)
  have eq₂ : slot w (index (p.1,r.2)) = slot w (index (p.1,p.2.1,r.2.2)) := by
    rcases hy with e|e
    · rw [← hc e]
    exact change_slot 7 4 (by unfold OddCoverPacked.Axis;decide) e _ _ (by unfold replaceAt index;dsimp;omega)
  have eq₃ : slot w (index (p.1,p.2.1,r.2.2)) = slot w (index p) := by
    rcases hz with e|e
    · rw [hb e]
    exact change_slot 1 7 (by unfold OddCoverPacked.Axis;decide) e _ _ (by unfold replaceAt index;dsimp;omega)
  refine le_trans ?_ (eq₁.trans (eq₂.trans eq₃)).le
  exact (calibrated s d ⟨l,hl⟩ r).ge.trans
    (dominates_sound h2 (fun i hi => (hw i hi).trans_lt (by decide))
      (fun i hi => (bounded h0 (by decide) i hi).trans_lt (by decide)) _ (position r))

lemma project_bound {u v : ℕ} (hu : u ≤ 11) (hv : v ≤ 8) (p : Cube) :
    C p (project J u v) (OddCoverPrefix21.proj (OddCoverPrefix21.grid s.val) (d,p) u v)
      3697551 := by
  have he (x y z : Bool) : C p (affine J u v x y z)
      (OddCoverPrefix21.plane (OddCoverPrefix21.grid s.val) (d,p) x y z u v)
      (63+12*63+12*63+108) := by
    have P (l : ℕ) (hl : l < 6) := projection (p:=p) s d x y z l hl
    have base := P (if u = 1 then if v = 1 then 0 else 1 else if v = 1 then 2 else 3)
      (by split_ifs <;> decide)
    have h : (u+1)*(v+1) ≤ 108 := Nat.mul_le_mul (by omega : u+1 ≤ 12) (by omega : v+1 ≤ 9)
    have hfill : C p (fill ((u+1)*(v+1))) ((u+1)*(v+1)) 108 :=
      ⟨fun i hi => (fill_slot (h.trans_lt (by decide)) hi).le.trans h,
        (fill_slot (h.trans_lt (by decide)) (position p)).ge⟩
    have hx := (P 4 (by decide)).mul (by omega : u-2 ≤ 12) (by decide)
    have hy := (P 5 (by decide)).mul (by omega : v-2 ≤ 12) (by decide)
    have t := ((base.add hx (by decide)).add hy (by decide)).add hfill (by decide)
    unfold affine OddCoverPrefix21.plane
    dsimp only
    split_ifs at t ⊢ <;> exact t
  exact combineN (fun x => combineN (fun y => combineN (he x y) (by omega) (by decide))
    (by omega) (by decide)) (by omega) (by decide)

end
end OddCoverTails21
