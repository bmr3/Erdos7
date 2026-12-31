import TailBound21
namespace OddCoverTails21
open OddCoverPacked OddCoverAxes OddCoverShape OddCoverLive OddCoverGroups
  OddCoverSum21 OddCoverCorners21 OddCoverVectors OddCoverInteger
noncomputable section
set_option maxHeartbeats 380000
set_option maxRecDepth 18000
attribute [local irreducible] fees geo

lemma aggregate (p : Cube) (x y : ℕ → ℕ) (n m : ℕ)
    (hm : n*m < B) (h : ∀ i < n, C p (x i) (y i) m) :
    C p (((List.range n).map x).sum) (sumN y n) (n*m) := by
  induction n with
  | zero => simp [C,sumN,slot]
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      sumN,Nat.succ_mul]
    rw [Nat.succ_mul] at hm
    exact (ih (by omega) fun i hi => h i (by omega)).add (h k k.lt_succ_self) hm

variable (s : Fin 6) (d : Fin 2)
local notation "J" => 2*s.val+d.val

theorem fee_bound (p : Cube) :
    OddCoverPrefix21.cost (OddCoverPrefix21.grid s.val) (d,p) rate ≤
      slot (totalFee J) (index p) := by
  suffices h : C p (totalFee J) (OddCoverPrefix21.cost (OddCoverPrefix21.grid s.val)
    (d,p) rate) (11*(8*2^54)) from h.2
  unfold totalFee OddCoverPrefix21.cost
  refine aggregate p _ _ 11 (8*2^54) (by decide) ?_
  intro i hi
  refine aggregate p _ _ 8 (2^54) (by decide) ?_
  intro j hj
  have h : (List.range 11).all (fun i => (List.range 8).all (layer J i)) = true :=
    (Bool.and_eq_true_iff.mp (passed ⟨J,by omega⟩)).2
  have e : layer J i j = true := List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simp only [layer,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  obtain ⟨⟨⟨hd,hm,hb⟩,hm'⟩,hcmp⟩ := e
  have hw := bounded hm' (hm.trans_lt (by decide))
  have hprod (k : ℕ) (hk : k < 140) := (Nat.mul_le_mul_left (denom i j) (hw k hk)).trans_lt hb
  have hslot (k : ℕ) (hk : k < 140) :
      slot (denom i j * fees J (8*i+j)) k = denom i j * slot (fees J (8*i+j)) k :=
    slot_mul (fun l hl => (hprod _ (hl.trans_lt hk)).trans (by decide : Half < B))
  have ht := (project_bound s d (u:=i+1) (v:=j+1) (by omega) (by omega) p).mul
    (by decide : 1729570368 ≤ 1729570368) (by decide)
  refine ⟨fun i hi => (hw i hi).trans hm,up_ceiling20 hd ?_⟩
  change _ ≤ denom i j * slot (fees J (8*i+j)) (index p)
  rw [← hslot _ (position p)]
  exact ht.2.trans (dominates_sound hcmp
    (fun k hk => (hslot k hk).trans_lt (hprod k hk))
    (fun k hk => (ht.1 k hk).trans_lt (by decide)) _ (position p))

private lemma payment {u : ℕ} (hu : u < 6) (q : Quad) :
    OddCoverPrefix21.cost (OddCoverPrefix21.grid u) q rate ≤
      slot (totalFee (2*u+q.1.val)) (index q.2) := by
  obtain ⟨b,p⟩ := q
  exact fee_bound ⟨u,hu⟩ b p

private lemma early_tail (F : Frame) (q : Quad) (P : Price) :
    (cut 1 11 8 (coarseLayer (early F) P q)).tail =
    (OddCoverPrefix21.split (leadingSite F (0,0,0)) P q).tail := by
  simp only [OddCoverPrefix21.split,cut,coarseLayer,fixed,early]

theorem all_tails (g : ℕ) (hg : g ∈ groups17) : (pieces g).tail ≤ endCap g := by
  have ht : slot (totalFee (plan g)) (index (mark g).2) = endCap g :=
    eq_of_beq (List.all_eq_true.mp funded g hg)
  rw [← ht]
  unfold plan
  refine le_trans ?_ (payment (shape_lt hg) (mark g))
  have h := OddCoverPrefix21.tail_bound (OddCoverPrefix21.geometry (g/560))
    (P:=hingeTwo (fun _ => rate)) (rate:=rate) (fun _ _ _ => rfl)
    (leadingSite (frame g) (0,0,0)) (mark g)
  rw [pieces,← hingeLayer_eq,early_tail]
  exact h

theorem reduced_edges
    (hr : ∀ g ∈ groups17, ∀ x, (pieces g).rows x ≤ rowCap g x)
    (hc : ∀ g ∈ groups17, ∀ y, (pieces g).cols y ≤ colCap g y) :
    OddCoverLow20.Reduced OddCoverSum21.low :=
  reduced_low ⟨hr,hc,all_tails⟩

end
end OddCoverTails21
#print axioms OddCoverTails21.all_tails
#print axioms OddCoverTails21.reduced_edges
