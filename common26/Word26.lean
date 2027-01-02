import Corner26

namespace CommonCorner26
open OddCoverReplay24
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false

theorem digit_mul {x k i : Nat} (h : ∀ t ≤ i, k * digit x t < B) :
    digit (k*x) i = k * digit x i := by
  have hq (j : Nat) (hj : j ≤ i) : top (k*x) j = k*top x j := by
    induction j with
    | zero => simp [top]
    | succ j ih =>
      rw [next_top,ih (by omega),split x j,Nat.mul_add,Nat.mul_left_comm k B,
        Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt (h j (by omega)),Nat.zero_add]
  rw [digit_top,hq i le_rfl,split x i,Nat.mul_add,Nat.mul_left_comm k B,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h i le_rfl)]

def Fits (x c : Nat) : Prop := ∀ j < 280, digit x j ≤ c

theorem fits_add {x c y d : Nat} (hx : Fits x c) (hy : Fits y d) (hc : c + d < B) :
    Fits (x+y) (c+d) ∧ ∀ j < 280, digit (x+y) j = digit x j + digit y j := by
  have he (j : Nat) (hj : j < 280) : digit (x+y) j = digit x j + digit y j :=
    digit_add fun t ht => lt_of_le_of_lt (Nat.add_le_add (hx _ (ht.trans_lt hj)) (hy _ (ht.trans_lt hj))) hc
  exact ⟨fun j hj => le_trans (he j hj).le (Nat.add_le_add (hx _ hj) (hy _ hj)),he⟩

theorem fits_mul {x c k d : Nat} (hx : Fits x c) (hk : k ≤ d) (hc : d * c < B) :
    Fits (k*x) (d*c) ∧ ∀ j < 280, digit (k*x) j = k * digit x j := by
  have he (j : Nat) (hj : j < 280) : digit (k*x) j = k*digit x j :=
    digit_mul fun t ht => lt_of_le_of_lt (Nat.mul_le_mul hk (hx _ (ht.trans_lt hj))) hc
  exact ⟨fun j hj => le_trans (he j hj).le (Nat.mul_le_mul hk (hx _ hj)),he⟩

theorem fits_sum {xs : List Nat} (hn : xs.length ≤ 20) (h : ∀ x ∈ xs, Fits x K) :
    Fits xs.sum (xs.length*K) ∧ ∀ j < 280, digit xs.sum j = (xs.map fun x => digit x j).sum := by
  induction xs with
  | nil => simp [Fits,digit]
  | cons x xs ih =>
    rw [List.length_cons] at hn
    obtain ⟨a,b⟩ := ih (by omega) (fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨c,d⟩ := fits_add (h x List.mem_cons_self) a (by unfold K B; omega)
    rw [List.sum_cons,List.length_cons, Nat.add_mul,Nat.one_mul,Nat.add_comm (xs.length*K) K]
    exact ⟨c,fun j hj => by rw [d _ hj,b _ hj,List.map_cons,List.sum_cons]⟩

theorem lim_digits : ∀ i : Fin 280, digit (ones 280 * L) i.val = L := by decide +kernel

theorem lim_sound {x y : Nat} (hx : Fits x (20*K)) (h : lim x y = true) :
    Fits (y-x) L ∧ ∀ j < 280, digit y j = digit x j + digit (y-x) j := by
  simp only [lim,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hd : Fits (y-x) L := by
    intro j hj
    have he : digit (ones 280 * L) j = L := lim_digits ⟨j,hj⟩
    have hm := da (y-x) (ones 280 * L) j
    rw [h.2,he] at hm
    exact hm.le.trans Nat.and_le_right
  refine ⟨hd,?_⟩
  have he := (fits_add hx hd (by decide)).2
  rwa [Nat.add_sub_of_le h.1] at he

theorem verify_sound {xs : List (Bool × Nat × Nat)} {D : Nat}
    (hv : verify xs D = true)
    (hb : ∀ r ∈ xs, r.1 = true → Fits r.2.1 K ∧ Fits r.2.2 K)
    (j : Nat) (hj : j < 280) :
    (∀ r ∈ xs, r.1 = true) ∧
    ∃ a, (xs.map fun r => digit r.2.1 j).sum + a = digit D j ∧
      ∀ r ∈ xs, digit r.2.2 j - digit r.2.1 j ≤ a := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hn,hs⟩,hc⟩,ht⟩ := hv
  let ys := xs.map (fun r => r.2.1)
  have hy : ys.length ≤ 20 := by simpa [ys] using hn
  have hh : ∀ t ∈ ys, Fits t K := by
    intro t h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact (hb r hr (hs r hr)).1
  obtain ⟨h₁,h₂⟩ := fits_sum hy hh
  have h₃ : Fits ys.sum (20*K) := fun t h => le_trans (h₁ t h) (Nat.mul_le_mul_right _ hy)
  obtain ⟨h₄,h₅⟩ := lim_sound h₃ hc
  refine ⟨hs,digit (D-ys.sum) j,?_,?_⟩
  · rw [h₅ j hj,h₂ j hj]
    simp only [ys,List.map_map,Function.comp_def]
  intro r hr
  obtain ⟨a,b⟩ := hb r hr (hs r hr)
  have h₆ : Fits r.2.2 (20*K) := fun t h => (b t h).trans (by decide)
  have he := (lim_sound h₆ (ht r hr)).2 j hj
  rw [(fits_add a h₄ (by decide)).2 j hj] at he
  omega
end CommonCorner26
#print axioms CommonCorner26.verify_sound
