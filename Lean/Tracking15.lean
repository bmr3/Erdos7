import Slots14
import Direct14

/-! One representative for each cofactor. Rejected indices may have
repeated slot numbers. Only accepted indices need to be separated. -/
namespace OddCoverGroups
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
variable {n : ℕ} {d : Table n} {q : Axis (Fin n)}
  {qs : List (Axis (Fin n))} {b : Fin n → ℕ} {m : ℕ} {M K : Finset (Fin n)}

structure Reps (d : Table n) (K : Finset (Fin n)) : Prop where
  covers : ∀ i, ∃ l ∈ K, tail7 d i = tail7 d l
  separates : ∀ i ∈ K, ∀ l ∈ K, tail7 d i = tail7 d l → i = l

theorem representatives (d : Table n) : ∃ K, Reps d K := by
  let T (i : Fin n) := univ.filter fun j => tail7 d i = tail7 d j
  have h (i : Fin n) : (T i).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let f := fun i => (T i).min' (h i)
  have eq (i : Fin n) : tail7 d i = tail7 d (f i) :=
    (mem_filter.mp (min'_mem _ (h i))).2
  refine ⟨univ.image f,fun i => ⟨f i,mem_image_of_mem f (mem_univ i),eq i⟩,?_⟩
  intro i hi l hl he
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  obtain ⟨k,_,rfl⟩ := mem_image.mp hl
  have hv := (eq j).trans (he.trans (eq k).symm)
  have ht : T j = T k := by simp only [T,hv]
  unfold f
  congr 1

structure Track (d : Table n) (qs : List (Axis (Fin n))) (m : ℕ)
    (b : Fin n → ℕ) (M : Finset (Fin n)) : Prop where
  pos : 0 < m
  bound : ∀ i ∈ M, b i < m
  respects : ∀ i l, tail7 d i = tail7 d l →
    b i = b l ∧ (i ∈ M ↔ l ∈ M) ∧ ∀ r ∈ qs, r.d i = r.d l
  separates : ∀ i ∈ M, ∀ l ∈ M, b i = b l →
    (∀ r ∈ qs, r.d i = r.d l) → tail7 d i = tail7 d l

def keep (q : Axis (Fin n)) (M : Finset (Fin n)) (j : ℕ) := M.filter fun i => q.d i ≤ j

theorem Track.step (H : Track d (q::qs) m b M) (j : ℕ) :
    Track d qs (m*(j+1)) (extend q j b) (keep q M j) := by
  refine ⟨Nat.mul_pos H.pos (Nat.succ_pos _),?_,?_,?_⟩
  · intro i hi
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    have h := Nat.mul_le_mul_right (j+1) (H.bound i hi)
    rw [Nat.succ_mul] at h
    unfold extend
    omega
  · intro i l he
    obtain ⟨hb,hm,hq⟩ := H.respects i l he
    have e := hq q (List.mem_cons_self ..)
    refine ⟨by simp [extend,hb,e],by simp [keep,hm,e],fun r hr => hq r (List.mem_cons_of_mem _ hr)⟩
  · intro i hi l hl hb hq
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    obtain ⟨he,hg⟩ := radix (a:=b i) (b:=b l) hi' hl' hb
    refine H.separates i hi l hl he ?_
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact hg
    · exact hq r hr

theorem start (d : Table n) (C : Config) :
    Track d ((axis d 0 C 2).eraseTarget :: later7 d C) 1 (fun _ => 0) univ := by
  refine ⟨by decide,fun _ _ => by decide,?_,?_⟩
  · intro i l h
    refine ⟨rfl,iff_of_true (mem_univ _) (mem_univ _),?_⟩
    intro r hr
    simp only [later7,after11,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 3
    · exact congrFun h 4
    · exact congrFun h 5
    · exact congrFun h 6
  · intro i _ l _ _ h
    funext k
    fin_cases k
    · exact h (axis d 0 C 2).eraseTarget (by simp)
    · exact h (axis d 0 C 3).eraseTarget (by simp [later7])
    · exact h (axis d 0 C 4).eraseTarget (by simp [later7,after11])
    · exact h (axis d 0 C 5).eraseTarget (by simp [later7,after11])
    · exact h (axis d 0 C 6).eraseTarget (by simp [later7,after11])
    · exact h (axis d 0 C 7).eraseTarget (by simp [later7,after11])
    · exact h (axis d 0 C 8).eraseTarget (by simp [later7,after11])

def live (q : Axis (Fin n)) (qs : List (Axis (Fin n))) (M : Finset (Fin n))
    (r : ℕ) (i : Fin n) : Prop :=
  i ∈ M ∧ i ∈ endpoints q qs univ ∧ q.d i = r+1

lemma Track.live_iff (H : Track d (q::qs) m b M) {i l : Fin n}
    (he : tail7 d i = tail7 d l) (r : ℕ) :
    live q qs M r i ↔ live q qs M r l := by
  obtain ⟨_,hm,hq⟩ := H.respects i l he
  have h : active qs i ↔ active qs l := by
    constructor <;> rintro ⟨k,hk,hl⟩
    · exact ⟨k,hk,(hq k (List.mem_cons_of_mem _ hk)) ▸ hl⟩
    · exact ⟨k,hk,(hq k (List.mem_cons_of_mem _ hk)).symm ▸ hl⟩
  simp only [live,endpoints,mem_filter,mem_univ,hm,h,hq q (List.mem_cons_self ..)]

lemma Track.live_inj (H : Track d (q::qs) m b M) {r : ℕ} {i l : Fin n}
    (hi : live q qs M r i) (hl : live q qs M r l) (he : b i = b l) :
    tail7 d i = tail7 d l := by
  refine H.separates i hi.1 l hl.1 he ?_
  intro k hk
  rcases List.mem_cons.mp hk with rfl|hk
  · exact hi.2.2.trans hl.2.2.symm
  · exact (endpoint_zero hi.2.1 hk).trans (endpoint_zero hl.2.1 hk).symm

end
end OddCoverGroups
#print axioms OddCoverGroups.representatives
#print axioms OddCoverGroups.start
#print axioms OddCoverGroups.Track.live_inj
