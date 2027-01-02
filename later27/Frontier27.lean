import Marked27
namespace Later27
open OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked OddCoverTail26 OddCoverTail26.OddCoverReserve
open OddCoverInteger OddCoverReplay25 Finset
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 35000
set_option Elab.async false
attribute [local irreducible] frame16 OddCoverTail26.index coefficient

theorem Six.map_uv {α β : Type} (h : Six α) (f : α → β) (u v : ℕ) :
    (h.map f).atUV u v = f (h.atUV u v) := by
  rcases u with _|_|u <;> cases v <;> rfl

theorem below_iff (x y : Face) :
    below x y = true ↔ ∀ u v : ℕ, x.atUV u v ≤ y.atUV u v := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ u v
    rcases u with _|_|u <;> cases v <;> simp only [Six.atUV] <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨h 0 0,h 0 1⟩,h 1 0⟩,h 1 1⟩,h 2 0⟩,h 2 1⟩

theorem reaches {x : Face} {xs : List Face} (h : x ∈ xs) :
    ∃ y ∈ front xs, ∀ u v, x.atUV u v ≤ y.atUV u v := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    rw [front]
    split
    · next hh =>
      rcases List.mem_cons.mp h with rfl|ht
      · obtain ⟨y,hy,he⟩ := List.any_eq_true.mp hh
        exact ⟨y,hy,(below_iff _ _).mp he⟩
      · exact ih ht
    · rcases List.mem_cons.mp h with rfl|ht
      · exact ⟨_,List.mem_cons_self, fun _ _ => Nat.le_refl _⟩
      obtain ⟨y,hy,he⟩ := ih ht
      by_cases hb : below y a = true
      · exact ⟨_,List.mem_cons_self,fun u v => (he u v).trans ((below_iff _ _).mp hb u v)⟩
      · exact ⟨y,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hy,by simp [hb]⟩),he⟩

def sixCost (L : Six Sums) (x : Face) :=
  ((List.range 12).map fun u => ((List.range 9).map fun v =>
    OddCoverInteger.up ((x.atUV u v + bias (L.atUV u v) u v)*C) (denX u*denY v)).sum).sum

def skyline (L : Six Sums) :=
  front ((List.range 280).map fun k => L.map (fun t => center t (decodeQ16 k)))

def localCheck (s lead vtx amt : ℕ) :=
  let S := Six.make fun u v => collect (560*s) (flat s lead vtx u v)
  (skyline S).all fun x => decide (sixCost S x ≤ amt)

theorem clipped (s lead p u v : ℕ) :
    (Six.make fun i j => collect (560*s) (flat s lead p i j)).atUV u v =
      collect (560*s) (flat s lead p u v) := by
  have he : flat s lead p (min u 2) (min v 1) = flat s lead p u v :=
    funext (flat_clip s lead p u v)
  have hu (f : ℕ → ℕ → Sums) :
      (Six.make f).atUV u v = f (min u 2) (min v 1) := by
    rcases u with _|_|u <;> cases v <;> simp only [Six.make,Six.atUV] <;> congr 1 <;> omega
  rw [hu,he]

theorem spatial134 {s lead p amt : ℕ} {e : Entry} (he : homogeneous s lead e = true)
    (ht : localCheck s lead p amt = true) :
    peak (560*s) ((site e p).mid 33) ≤ amt := by
  let S := Six.make fun u v => collect (560*s) (flat s lead p u v)
  apply Finset.sup_le
  intro q _
  have hm : S.map (fun t => center t q) ∈
      (List.range 280).map (fun k => S.map (fun t => center t (decodeQ16 k))) := by
    exact List.mem_map.mpr ⟨quadIndex q,List.mem_range.mpr (quadIndex_lt q),by rw [decode_index]⟩
  obtain ⟨x,hx,hv⟩ := reaches hm
  have hp : sixCost S x ≤ amt := of_decide_eq_true (List.all_eq_true.mp ht x hx)
  refine (Nat.min_le_left _ _).trans (le_trans ?_ hp)
  let A := fun u v => OddCoverInteger.up
      ((x.atUV u v + bias (S.atUV u v) u v)*C) (denX u*denY v)
  have ha : overLayers A = sixCost S x := by simp only [overLayers,fin_list];rfl
  rw [← ha]
  apply layer_mono
  intro u v
  have hv' := hv u v
  rw [Six.map_uv] at hv'
  refine (mark_layer (flat s lead p u v) _ q u v (flat_eq he p u v)).trans ?_
  change OddCoverInteger.up _ _ ≤ OddCoverInteger.up
      ((x.atUV u v + bias (S.atUV u v) u v)*C) (denX u*denY v)
  have hs : S.atUV u v = _ := clipped s lead p u v
  rw [← hs,exactMark]
  unfold OddCoverInteger.up
  exact Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hv' _)) _) _)

end
end Later27
#print axioms Later27.spatial134
