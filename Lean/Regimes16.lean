import Partition16

/-! Each arithmetic obligation is now indexed directly by the three
natural numbers in the external audit. None of the four inequalities
is taken as an axiom. -/
namespace OddCoverGroups
open Finset OddCoverShape OddCoverMixed OddCoverMargin OddCoverReserve
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

lemma formOf16_mem (n : ℕ) : formOf16 n ∈ forms := by
  unfold formOf16
  split_ifs <;> decide

def frame16 (n : ℕ) : Frame :=
  canonicalFrame (formOf16 n).1 (formOf16 n).2.1 (formOf16 n).2.2 (formOf16_mem n)

lemma frame_decode16 (t : Form16) (h : t ∈ forms) :
    frame16 (formCode16 t) = canonicalFrame t.1 t.2.1 t.2.2 h := by
  unfold frame16
  generalize_proofs p
  revert p
  rw [decode16 t h]
  intro
  rfl

lemma site_decode16 (v : Row × VertY) :
    decodeV16 (vertexCode v).val = v :=
  vertexCode.injective (Fin.ext (vcode16 _ (vertexCode v).isLt))

lemma quad_decode16 (j : Quad) :
    decodeQ16 (quadCode j).val = j :=
  quadCode.injective (Fin.ext (qcode16 _ (quadCode j).isLt))

def KeyBudget16 (k : Id16) : Prop :=
  PrimaryKey15 (frame16 k.1) (decodeV16 k.2.2) (decodeQ16 k.2.1)

lemma keyBudget16_eq (t : Form16) (ht : t ∈ forms) (x : Key16) :
    KeyBudget16 (id16 t x) ↔
      PrimaryKey15 (canonicalFrame t.1 t.2.1 t.2.2 ht) x.1 x.2 := by
  simp only [KeyBudget16,id16,frame_decode16 t ht,site_decode16,quad_decode16]

def Regime16 (s : Finset Id16) : Prop := ∀ k ∈ s, KeyBudget16 k

lemma labels_iff16 : Regime16 labels16 ↔ Primary16 := by
  constructor
  · intro h b r c ha x hx
    exact (keyBudget16_eq (b,r,c) ha x).mp (h _ (labels16_mem ha hx))
  · intro h k hk
    obtain ⟨⟨t,x⟩,hm,rfl⟩ := mem_image.mp hk
    have ht : t ∈ forms := (mem_sigma.mp hm).1
    have hx : x ∈ keys16 t.1 t.2.1 t.2.2 := List.mem_toFinset.mp (mem_sigma.mp hm).2
    exact (keyBudget16_eq t ht x).mpr (h _ _ _ ht x hx)

lemma regime_union16 (u v : Finset Id16) :
    Regime16 (u ∪ v) ↔ Regime16 u ∧ Regime16 v := by
  refine ⟨fun h => ⟨fun k hk => h _ (mem_union_left _ hk),
    fun k hk => h _ (mem_union_right _ hk)⟩,?_⟩
  exact fun h k hk => (mem_union.mp hk).elim (h.1 k) (h.2 k)

attribute [local irreducible] coarse16 middle16 hard16 ordinary16 special16 labels16

theorem primary_partition16 : Primary15 ↔
    Regime16 coarse16 ∧ Regime16 middle16 ∧ Regime16 ordinary16 ∧ Regime16 special16 := by
  rw [← primary16_iff,← labels_iff16,partition16,hard_split16,
    regime_union16,regime_union16,regime_union16]
  exact ⟨fun h => ⟨h.1,h.2.2,h.2.1.2,h.2.1.1⟩,fun h => ⟨h.1,⟨h.2.2.2,h.2.2.1⟩,h.2.1⟩⟩

theorem direct_of_partition16 (c : Regime16 coarse16) (m : Regime16 middle16)
    (o : Regime16 ordinary16) (s : Regime16 special16) : Direct14 :=
  direct_of_primary (primary_partition16.mpr ⟨c,m,o,s⟩)

theorem rank_ten_of_partition16 (hc : Regime16 coarse16) (hm : Regime16 middle16)
    (ho : Regime16 ordinary16) (hs : Regime16 special16)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_direct (direct_of_partition16 hc hm ho hs) c

end
end OddCoverGroups
#print axioms OddCoverGroups.primary_partition16
#print axioms OddCoverGroups.direct_of_partition16
#print axioms OddCoverGroups.rank_ten_of_partition16
#check OddCoverGroups.rank_ten_of_partition16
