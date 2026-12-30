import Numeric13
import Quarter13

/-!
# A forced fourfold incidence on the bounded part alone

Even after all labels outside the short box are removed, a low-point
obstruction forces four simultaneous anchors with a common tail at
thousands of points. This conclusion needs no finite testing hypothesis.
-/
namespace OddCoverMargin
open OddCoverLive OddCoverMixed OddCoverTriple OddCoverAnalytic OddCoverBridge Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
variable {n m : ℕ}

def dense (d t : Table n) (z : Point) : Prop :=
  ∃ a, 4 ≤ (hits d t z a).card

def sparseFree (H : Height) (d t : Table n) :=
  (box (H 0) (H 1)).filter (fun z => free d t z.1 z.2 ∧ ¬ dense d t z)

def crowded (d t : Table n) :=
  (cleared 3 2 d t).filter (dense d t)

lemma local_gap (d t : Table n) (z : Point) (h : free d t z.1 z.2) (hl : ¬ dense d t z) :
    cutoff ≤ margin d t z (2,0,0) := by
  have h3 : ∀ a, (hits d t z a).card ≤ 3 :=
    fun a => Nat.le_of_lt_succ (lt_of_not_ge (fun he => hl ⟨a,he⟩))
  have e : knob 2 = 3 := by norm_num [knob]
  simp only [margin,if_pos h,localPrice,e,Fin.val_zero,Nat.cast_zero]
  refine le_min (by norm_num [cutoff]) (le_trans ?_ (le_max_right _ _))
  have hh := low_explicit d (weights_nn d t z.1 z.2) (OddCoverTriple.small d t z h3)
  unfold maximum at hh
  unfold cutoff
  linarith

theorem sparse_bound {H : Height} {d t : Table n} (hi : Function.Injective d)
    (f : Fin m → Fin n) (hf : Function.Injective f)
    (hr : ∀ i, small H d i ↔ i ∈ Set.range f)
    (hc : ¬ Cheap d t) :
    ((sparseFree H (d ∘ f) (residue d t ∘ f)).card : ℝ) * cutoff ≤
      size (H 0) (H 1) * tailCost H := by
  by_contra! h
  apply hc
  refine lift_test hi f hf hr ⟨fun _ => (2,0,0), h.trans_le ?_⟩
  rw [← nsmul_eq_mul,← sum_const, sparseFree, sum_filter]
  refine sum_le_sum fun z _ => ?_
  split
  · next h => exact local_gap _ _ z h.1 h.2
  · unfold margin; split
    · exact le_min zero_le_one (le_max_left _ _)
    · exact le_rfl

theorem frequent {d t : Table n} (hi : Function.Injective d) (hn : ∀ i, d i ≠ 0)
    (f : Fin m → Fin n) (hf : Function.Injective f)
    (hr : ∀ i, small short d i ↔ i ∈ Set.range f)
    (hc : ¬ Cheap d t) :
    59521 ≤ (crowded (d ∘ f) (residue d t ∘ f)).card := by
  let D := d ∘ f
  let T := residue d t ∘ f
  have h := sparse_bound hi f hf hr hc
  have he : size (short 0) (short 1) = 455625 := by
    change (3:ℝ)^6 * 5^4 = _
    norm_num
  rw [he] at h
  have ha : (sparseFree short D T).card ≤ 54880 := by
    by_contra! hn'
    have hw : (54881:ℝ) ≤ (sparseFree short D T).card := by
      exact_mod_cast (show 54881 ≤ _ from hn')
    change (↑(sparseFree short D T).card : ℝ) * cutoff ≤ _ at h
    unfold cutoff at h
    linarith [short_bound]
  have h1 : ∀ k, D k 0 ≤ 3+3 := fun k => ((hr (f k)).mpr ⟨k,rfl⟩) 0
  have h2 : ∀ k, D k 1 ≤ 2+2 := fun k => ((hr (f k)).mpr ⟨k,rfl⟩) 1
  have hl := OddCoverShape.quarter 3 2 D T (hi.comp hf) (fun k => hn (f k)) h1 h2
  have same : sparseFree short D T = (cleared 3 2 D T).filter (fun z => ¬dense D T z) := by
    unfold sparseFree cleared
    rw [filter_filter]
    rfl
  rw [same] at ha
  have hs := card_filter_add_card_filter_not (s:=cleared 3 2 D T) (dense D T)
  change 59521 ≤ ((cleared 3 2 D T).filter (dense D T)).card
  norm_num at hl
  omega

theorem restrict_labels (H : Height) (d : Table n) :
    ∃ (m : ℕ) (f : Fin m → Fin n), Function.Injective f ∧
      ∀ i, small H d i ↔ i ∈ Set.range f := by
  let S := univ.filter (small H d)
  let e := Fintype.equivFin S
  let f : Fin (Fintype.card S) → Fin n := fun i => (e.symm i).val
  refine ⟨_, f, Subtype.val_injective.comp e.symm.injective, ?_⟩
  intro i
  constructor
  · intro h
    let u : S := ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩⟩
    exact ⟨e u,by simp [f,u]⟩
  · rintro ⟨j,rfl⟩
    exact (mem_filter.mp (e.symm j).property).2

/-- The table t is taken after compression to the smallest nine primes.
The depth vectors themselves are those of the original moduli. -/
theorem forced_short {L r : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    (e : (univ.lcm m).primeFactors.card = r) (hr : r ≤ 9) :
    ∃ p : Fin r → ℕ, StrictMono p ∧ (∀ j, (p j).Prime ∧ p j ≠ 2) ∧
      Set.range p = ↑(univ.lcm m).primeFactors ∧
      let D := OddCoverCheckpoint.depths m hr p
      ∃ (t : Table L) (l : ℕ) (f : Fin l → Fin L), AllWords D t ∧ Function.Injective f ∧
        (∀ i, small short D i ↔ i ∈ Set.range f) ∧
        59521 ≤ (crowded (D ∘ f) (residue D t ∘ f)).card := by
  obtain ⟨p,hs,hp,he,hg⟩ := to_grid_exact c e
  obtain ⟨t,hi,hn,h⟩ := compress_exact hr (by decide +kernel : ∀ j, 1 < minimal j)
    (dominates hr hs hp) hg
  obtain ⟨l,f,hf,hf'⟩ := restrict_labels short (OddCoverCheckpoint.depths m hr p)
  exact ⟨p,hs,hp,he,t,l,f,h,hf,hf',frequent hi hn f hf hf' (t:=t) (fun hh => cheap_excludes hh h)⟩

/-- Four distinct original moduli share a nonzero vector of the last seven
exponents, with all nine exponents bounded by the explicit short box. -/
def repeatFour (d : Table n) : Prop :=
  ∃ a : List ℕ, a ≠ [0,0,0,0,0,0,0] ∧
    4 ≤ (univ.filter (fun i => small short d i ∧ tailVector d i = a)).card

private lemma free_dense {A B : ℕ} {D T : Table m}
    (hc : 0 < ((cleared A B D T).filter (dense D T)).card) :
    ∃ z : Point, free D T z.1 z.2 ∧ dense D T z := by
  obtain ⟨z,hz⟩ := card_pos.mp hc
  obtain ⟨h,k⟩ := mem_filter.mp hz
  exact ⟨z,(mem_cleared.mp h).2,k⟩

theorem from_crowded (d : Table n) (t : Table m) (f : Fin m → Fin n)
    (hf : Function.Injective f) (hr : ∀ i, small short d i ↔ i ∈ Set.range f)
    (hc : 0 < (crowded (d ∘ f) t).card) : repeatFour d := by
  unfold crowded at hc
  obtain ⟨z,hz',a,ha⟩ := free_dense hc
  refine ⟨a,?_,ha.trans ?_⟩
  · intro e
    obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) ha)
    obtain ⟨hi',hi''⟩ := (mem_filter.mp hi).2
    obtain ⟨j,hj,he⟩ := hz' i hi'
    rw [e] at hi''
    simp only [tailVector,List.cons.injEq] at hi''
    clear * - hj he hi''
    fin_cases j <;> simp_all
  · apply card_le_card_of_injOn f
    · intro i hi
      change i ∈ hits (d ∘ f) t z a at hi
      change f i ∈ univ.filter (fun j => small short d j ∧ tailVector d j = a)
      rw [mem_filter]
      exact ⟨mem_univ _,(hr (f i)).mpr ⟨i,rfl⟩,(mem_filter.mp hi).2.2⟩
    · exact hf.injOn

theorem forced_moduli {L r : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    (e : (univ.lcm m).primeFactors.card = r) (hr : r ≤ 9) :
    ∃ p : Fin r → ℕ, StrictMono p ∧ (∀ j, (p j).Prime ∧ p j ≠ 2) ∧
      Set.range p = ↑(univ.lcm m).primeFactors ∧
      repeatFour (OddCoverCheckpoint.depths m hr p) := by
  obtain ⟨p,hs,hp,he,t,l,f,_,hf,hf',hc⟩ := forced_short c e hr
  exact ⟨p,hs,hp,he,from_crowded _ _ f hf hf' (lt_of_lt_of_le (by decide : 0 < 59521) hc)⟩

theorem rank_ten_without_four {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    (h : ∀ {r : ℕ} (hr : r ≤ 9) (p : Fin r → ℕ), StrictMono p →
      (∀ j, (p j).Prime ∧ p j ≠ 2) → Set.range p = ↑(univ.lcm m).primeFactors →
      ¬repeatFour (OddCoverCheckpoint.depths m hr p)) :
    10 ≤ (univ.lcm m).primeFactors.card := by
  by_contra! hh
  obtain ⟨p,hs,hp,he,hc⟩ := forced_moduli c rfl (by omega)
  exact h (by omega) p hs hp he hc

end
end OddCoverMargin
#print axioms OddCoverMargin.sparse_bound
#print axioms OddCoverMargin.frequent
#print axioms OddCoverMargin.forced_short
#print axioms OddCoverMargin.forced_moduli
#print axioms OddCoverMargin.rank_ten_without_four
