import Base13

namespace OddCoverAnalytic.Offsets
open Finset OddCoverLive OddCoverSplit OddCoverMixed
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 650

def linear (f : ℕ → ℝ) := ∃ a b : ℝ, ∀ n : ℕ, 16 ≤ n → f n = a*n+b

lemma linear_charges (qs : List (ℕ × ℝ)) : linear (charges qs) := by
  induction qs with
  | nil => exact ⟨0,0,fun n _ => by simp [charges]⟩
  | cons q qs ih =>
    obtain ⟨p,c⟩ := q
    obtain ⟨a,b,h⟩ := ih
    let v (j : ℕ) := tail16 p c j - tail16 p c (j+1)
    let d := denom p (threshold p)
    let u := c/((p:ℝ)^16*((p:ℝ)-1))
    refine ⟨1/d + (∑ j ∈ range 17, v j * (a*(j+1:ℝ))) + u*a,
      (∑ j ∈ range 17, v j*b) - (threshold p:ℝ)/d,?_⟩
    intro n hn
    have step (j : ℕ) (hj : 0 < j) : 16 ≤ n*j := hn.trans (Nat.le_mul_of_pos_right _ hj)
    have eq (j : ℕ) (_ : j ∈ range 17) : v j * charges qs (n*(j+1)) =
        v j * (a*((j:ℝ)+1)) * n + v j*b := by
      rw [h _ (step _ (by omega))]
      push_cast
      ring
    rw [charges, excess, Nat.cast_sub ((small_threshold p).trans hn)]
    change _ + ((∑ j ∈ range 17, v j * charges qs (n*(j+1))) +
      u*(charges qs (n*18) - charges qs (n*17))) = _
    rw [sum_congr rfl eq,sum_add_distrib,← sum_mul,h _ (step 18 (by decide)),
      h _ (step 17 (by decide))]
    push_cast
    unfold d
    ring

def val (z n : ℕ) : ℕ :=
  (z >>> (640*min 16 n)) % (2^640) + (n-16) * (z >>> (640*17))

def scaled (f : ℕ → ℝ) (d z : ℕ) : Prop := ∀ n : ℕ, (d:ℝ)*f n = (val z n:ℝ)

lemma extend {f : ℕ → ℝ} {d z : ℕ} (hl : linear f)
    (h : ∀ n : ℕ, n < 18 → (d:ℝ)*f n = (val z n:ℝ)) : scaled f d z := by
  intro n
  by_cases hn : n < 18
  · exact h n hn
  obtain ⟨a,b,he⟩ := hl
  have h16 := h 16 (by decide)
  have h17 := h 17 (by decide)
  rw [he _ (by decide)] at h16 h17
  rw [he n (by omega)]
  let v := (z >>> (640*16)) % (2^640)
  let s := z >>> (640*17)
  change _ = ((v + 0*s : ℕ):ℝ) at h16
  change _ = ((v + 1*s : ℕ):ℝ) at h17
  rw [val,min_eq_left (by omega : 16 ≤ n),Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 16 ≤ n)]
  change _ = (v:ℝ) + ((n:ℝ) - (16:ℕ)) * s
  push_cast at h16 h17 ⊢
  linear_combination (17-(n:ℝ))*h16 + ((n:ℝ)-16)*h17

def den (p t : ℕ) := (p-1-t) * p^16
def cap (p t : ℕ) := ((p:ℝ)-1) / denom p t
def tail (p t j : ℕ) : ℕ :=
  if j ≤ 16 then (if j = 0 then den p t else (p-1)*p^(16-j)) else 0

lemma dt {p t : ℕ} (hp : t+1 < p) : ((p-1-t:ℕ):ℝ) = denom p t := by
  rw [Nat.cast_sub (by omega : t ≤ p-1),Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  rfl

lemma dt_pos {p t : ℕ} (hp : t+1 < p) : 0 < denom p t := by
  rw [← dt hp]
  exact_mod_cast (by omega : 0 < p - 1 - t)

lemma tail_eq {p t : ℕ} (hp : t+1 < p) (j : ℕ) :
    (den p t:ℝ) * tail16 p (cap p t) j = (tail p t j:ℝ) := by
  have hd := dt_pos hp
  have hp' : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  unfold tail tail16
  split_ifs
  · ring
  · next hj _ =>
    rw [den,Nat.cast_mul,dt hp,Nat.cast_pow,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_one,Nat.cast_pow,cap]
    field_simp
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hj,mul_comm]
  · simp

def dot (p t z n : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => dot p t z n j + ((tail p t j:ℤ) - tail p t (j+1)) * val z (n*(j+1))

def invoice (p t d z n : ℕ) : ℤ :=
  ((n-t : ℕ):ℤ) * p^16 * d + dot p t z n 17 + val z (n*18) - val z (n*17)

lemma dot_eq {p t d z : ℕ} {f : ℕ → ℝ} (hp : t+1 < p) (hf : scaled f d z)
    (n m : ℕ) :
    ((den p t:ℝ)*d) * (∑ j ∈ range m,
      (tail16 p (cap p t) j - tail16 p (cap p t) (j+1)) * f (n*(j+1))) =
      (dot p t z n m : ℝ) := by
  induction m with
  | zero => simp [dot]
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih,dot,Int.cast_add,Int.cast_mul,Int.cast_sub]
    push_cast
    rw [← tail_eq hp,← tail_eq hp,← hf]
    ring

lemma invoice_eq {p t d z : ℕ} {f : ℕ → ℝ} (hp : t+1 < p) (hf : scaled f d z)
    (n : ℕ) :
    ((den p t * d:ℕ):ℝ) *
      (excess t n / denom p t + expect16 p (cap p t) f n) =
      (invoice p t d z n:ℝ) := by
  have hd := dt_pos hp
  have hp' : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
  have ha : (den p t:ℝ) * (cap p t / ((p:ℝ)^16*((p:ℝ)-1))) = 1 := by
    rw [den,Nat.cast_mul,dt hp,Nat.cast_pow,cap]
    field_simp
  have hb : (den p t:ℝ) * (excess t n / denom p t) = ((n-t:ℕ):ℝ) * (p:ℝ)^16 := by
    rw [den,Nat.cast_mul,dt hp,Nat.cast_pow,excess]
    field_simp
  rw [Nat.cast_mul,expect16,mul_add,mul_add ((den p t:ℝ)*d) (∑ _ ∈ _, _),dot_eq hp hf,
    invoice]
  push_cast
  rw [← hf,← hf,← hb]
  linear_combination (d:ℝ) * (f (n*18)-f (n*17)) * ha

def test (p t d z w : ℕ) : Bool :=
  (List.range 18).all (fun n => decide (invoice p t d z n = (val w n:ℤ)))

lemma transfer {p t d z w : ℕ} {qs : List (ℕ × ℝ)} {c : ℝ} (ht : threshold p = t)
    (hp : t+1 < p) (hc : cap p t = c) (hf : scaled (charges qs) d z)
    (h : test p t d z w = true) :
    scaled (charges ((p,c)::qs)) (den p t*d) w := by
  refine extend (linear_charges _) ?_
  intro n hn
  have hh := of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr hn))
  rw [charges,ht,← hc,invoice_eq hp hf,hh]
  simp

lemma initial : scaled (charges []) 1 0 := by
  intro n
  simp [charges,val]

lemma result {t d z a b : ℕ} {qs : List (ℕ × ℝ)} (hp : t+1 < 7)
    (ht : 1 ≤ t) (hf : scaled (charges qs) d z) (hd : 0 < d) (hb : 0 < b)
    (h : invoice 7 t d z 1 * b = (a:ℤ) * (den 7 t*d:ℕ)) :
    expect16 7 (cap7 t) (charges qs) 1 = (a:ℝ) / b := by
  have hs := invoice_eq hp hf 1
  have he : excess t 1 = 0 := by simp [excess,Nat.sub_eq_zero_of_le ht]
  have hc : cap 7 t = cap7 t := by norm_num [cap,cap7,denom]
  rw [he,zero_div,zero_add,hc] at hs
  have hh := congrArg (fun x : ℤ => (x:ℝ)) h
  simp only [Int.cast_mul, Int.cast_natCast] at hh
  have hd' : 0 < den 7 t*d := Nat.mul_pos (Nat.mul_pos
    (by omega : 0 < 7-1-t) (by decide : 0 < 7^16)) hd
  apply (mul_right_inj' (by exact_mod_cast (Nat.ne_of_gt hd') :
    ((den 7 t*d:ℕ):ℝ) ≠ 0)).mp
  rw [hs,← mul_div_assoc,eq_div_iff (by positivity : (b:ℝ) ≠ 0),mul_comm _ (a:ℝ)]
  exact hh

end
end OddCoverAnalytic.Offsets
