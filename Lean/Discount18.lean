import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import JoinBlend17
import ResMass17

/-! Share the continuation maxima between initial records with identical
active-cell prices. The low tariff keeps its original marked quadruple.
The grouping uses only the central knob and preserves all integer roundings. -/
namespace OddCoverPacked
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverInteger OddCoverCoarse OddCoverSummary
open scoped Classical
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000
set_option Elab.async false

/-- Ten bits per group within a given shape. See exact/discount18.py. -/
def discountWord18 : ℕ → ℕ
  | 0 => 0x7640075c0072400000000000073c0000000000007240071c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006840067c0064400000000000065c0000000000006440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c4004bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c000000000000000000000000000000000000000000000000000000000
  | 1 => 0x7a40079c007640072c000000077c0000000000007640075c0072400000000000073c000000072c007240071c00000000000000000000000000000000000000000000000000006c4006bc006840064c000000069c0000000000006840000000644000000000000000000000064c006440063c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fc00000004ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x6840067c0000000644006640064400000000000064400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a40059c000000058c005840057c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c4004bc00000004ac004a40049c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002240021c000000020c002040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001440013c000000012c00124000ec0000000000000000000000000000ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000640005c000000004c000440000c00000000000000000000000000000c0000000
  | 3 => 0x6c4006bc006840064c006a40064c0064c00000006840067c00000006440066400644000000064c006440000000000400004000040000000000000000000000000000000000005e4005dc005d4005cc005c4005bc005b400000005a40059c000000058c005840057c000000000040000400000000040000400004000000000000000000000000000000000000504004fc004f4004ec004e4004dc004d400000004c4004bc00000004ac0000040484000000048c0048400000000004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002640025c002540024c00244000004023400000000004021c000000000040000400004000000000400004000000000400004000040000000000000000000000000000000000001740017c001740016c001640012c000f400000000004013c000000012c00124000ec00000000004000040000000f4000ec000e400000000000000000000000000000000000000940009c000940008c000840004c0001400000000640005c000000004c000440000c00000000240002400000000140000c0000400
  | 4 => 0x7a40079c007640072c007840072c0072c00000007640075c00000007240074400724000000072c007240000000000700007000070000000000000000000000000000000000006c4006bc006840064c006a40064c0064c00000006840067c00000000007066400000700000064c0000070000000007000070000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504004fc004f4004ec004e4004dc004d400000004c4004bc00000004ac004a40049c000000048c00000700000000070000700007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007033c003340032c003240031c003140000000304002fc00000002ec002e4002dc0000000000700007000000000700007000070000000000000000000000000000000000000007025c000007024c002440023c0023400000000007000070000000007000070000700000000070000700000000070000700007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000940009c000940008c000840004c0001400000000640005c000000004c000440000c00000000240002400000000140000c0000400
  | 5 => 0x6c4006bc006840064c006940069c0069400000006840067c0064400000006640065c000000064c006440063c0000000624006240000000000000000000000000000000000000000005dc005d4005cc00000000000000000000005a40059c00594000000000000000000000056c005640055c0000000000000000000000000000000000000000000000000000504004fc004f4004ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

def rep18 (g : ℕ) := 560*(g/560) + ((discountWord18 (g/560) >>> (10*(g%560))) % 1024)
def reps18 := groups17.filter fun g => rep18 g == g

/-- The subtraction term for the central multiplier, before clipping. -/
def cut18 (g : ℕ) (F : Frame) (z : Grid) :=
  let j := decodeQ16 (g/2%280)
  42*(if g%2 = 0 then 0 else j.score F z) - 49

def match18 (g h : ℕ) :=
  let F := frame16 (g/560)
  (List.finRange 5).all fun i => (List.finRange 4).all fun c =>
    if (branch i,c) ≠ (F.b,0) ∧ (i,c) ≠ (F.r,F.c)
    then cut18 g F (i,c) == cut18 h F (i,c) else true

def check18 (g : ℕ) : Bool :=
  let h := rep18 g
  decide (h < 3360) && groupsMask.testBit h && (rep18 h == h) &&
    (h/560 == g/560) && (h == g || match18 g h)

private theorem discounts_checked18 : groups17.all check18 = true := by decide +kernel

theorem reps18_counts :
    reps18.length = 207 ∧
    ((List.range 6).map fun s => (reps18.filter fun g => g/560 == s).length) =
      [13,20,29,62,57,26] := by decide +kernel

theorem reps18_nodup : reps18.Nodup := group_count.1.filter _

theorem representative18 {g : ℕ} (hg : g ∈ groups17) :
    rep18 g ∈ reps18 ∧ rep18 g / 560 = g / 560 ∧
    ∀ z ∈ (frame16 (g/560)).active,
      cut18 g (frame16 (g/560)) z = cut18 (rep18 g) (frame16 (g/560)) z := by
  have h := List.all_eq_true.mp discounts_checked18 g hg
  simp only [check18,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlt,hm⟩,he⟩,hs⟩,hc⟩ := h
  refine ⟨List.mem_filter.mpr ⟨mem_member hlt hm,beq_iff_eq.mpr he⟩,hs,?_⟩
  rintro ⟨i,c⟩ hz
  rcases hc with he|hc
  · rw [he]
  · have hh := List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_finRange _))
      c (List.mem_finRange _)
    rw [if_pos (mem_filter.mp hz).2] at hh
    exact beq_iff_eq.mp hh

/-- Pack each active cut into a seven-bit field. Inactive fields are zero.
Sorting the 207 witnesses by this number gives a short separation proof. -/
def stamp18 (g : ℕ) :=
  let F := frame16 (g/560)
  (g/560)*2^140 + ((List.finRange 5).map fun i =>
    ((List.finRange 4).map fun c =>
      if (branch i,c) ≠ (F.b,0) ∧ (i,c) ≠ (F.r,F.c)
      then cut18 g F (i,c) <<< (7*(4*i.val+c.val)) else 0).sum).sum

private def ordered18 : List ℕ :=
  [ 0,455,23,407,463,401,457,303,415,471,305,417,473,560,959,1015,
    1023,961,1017,1031,599,983,1039,875,963,1019,977,1033,879,991,1047,993,
    1049,1120,1145,1123,1137,1139,1201,1179,1193,1195,1249,1251,1257,1415,1419,1417,
    1143,1471,1473,1475,1199,1255,1521,1529,1423,1479,1535,1425,1481,1537,1744,1689,
    1681,1705,1683,1697,1717,1685,1699,1713,1715,1737,1739,1753,1773,1741,1755,1769,
    1771,1821,1825,1827,1829,1833,1969,1979,1703,2031,2033,2035,1759,1815,2081,2089,
    1983,2039,2095,1971,1991,1989,1995,1993,1719,2045,2047,2049,2051,1775,1831,2083,
    2105,1985,1997,2041,2053,2097,1999,2055,2111,2001,2057,2113,2352,2249,2241,2265,
    2243,2257,2277,2245,2259,2273,2275,2381,2383,2385,2387,2423,2425,2427,2437,2439,
    2441,2443,2433,2445,2535,2539,2537,2263,2649,2431,2697,2705,2543,2655,2711,2531,
    2549,2551,2555,2553,2279,2391,2643,2665,2447,2699,2721,2545,2557,2657,2713,2559,
    2671,2727,2561,2673,2729,2800,3193,3143,3199,3209,3207,3145,3157,3201,3159,3215,
    3221,3223,3147,3115,3171,3203,3117,3161,3173,3217,3119,3175,3231,3121,3233 ]

private theorem order_mem18 : reps18.all (ordered18.contains ·) = true := by decide +kernel
private theorem order_inc18 :
    List.IsChain (· < ·) (ordered18.map stamp18) := by decide +kernel

/-- No two representatives of the same shape have the same vector of
discounts on the active cells. This proves minimality only for grouping
by shape and discount vector. -/
theorem unique18 {g h : ℕ} (hg : g ∈ reps18) (hh : h ∈ reps18) (hs : g/560 = h/560)
    (hc : ∀ z ∈ (frame16 (g/560)).active,
      cut18 g (frame16 (g/560)) z = cut18 h (frame16 (g/560)) z) : g = h := by
  have ho : (ordered18.map stamp18).Nodup :=
    (List.isChain_iff_pairwise.mp order_inc18).imp (fun ha => Nat.ne_of_lt ha)
  have cover {x : ℕ} (hx : x ∈ reps18) : x ∈ ordered18 :=
    List.contains_iff_mem.mp (List.all_eq_true.mp order_mem18 x hx)
  apply List.inj_on_of_nodup_map ho (cover hg) (cover hh)
  simp only [stamp18,← hs]
  apply congrArg (fun n => (g/560)*2^140 + n)
  congr 2
  funext i
  congr 2
  funext c
  split
  · rename_i hz
    rw [hc (i,c) (mem_filter.mpr ⟨mem_univ _,hz⟩)]
  · rfl

theorem same_rep18 {g h : ℕ} (hg : g ∈ groups17) (hh : h ∈ groups17) :
    rep18 g = rep18 h ↔ g/560 = h/560 ∧
      ∀ z ∈ (frame16 (g/560)).active,
        cut18 g (frame16 (g/560)) z = cut18 h (frame16 (g/560)) z := by
  obtain ⟨mg,sg,cg⟩ := representative18 hg
  obtain ⟨mh,sh,ch⟩ := representative18 hh
  constructor
  · intro hr
    have hs : g/560 = h/560 := sg.symm.trans ((congrArg (· / 560) hr).trans sh)
    rw [← hs] at ch
    refine ⟨hs,fun z hz => ?_⟩
    rw [cg z hz,ch z hz,hr]
  · rintro ⟨hs,hc⟩
    rw [← hs] at ch
    apply unique18 mg mh (sg.trans (hs.trans sh.symm))
    rw [sg]
    intro z hz
    rw [← cg z hz,← ch z hz,hc z hz]

/-- The six light tags involving seven and the six residual tags with
seven already present are independent of all initial discounts. -/
def fixed18 (r : Profile15) : Bool :=
  match r with
  | .inl v => tagMask v.val % 2 == 1
  | .inr t => t.1

theorem fixed18_count : (∑ r : Profile15, if fixed18 r then 1 else 0 : ℕ) = 12 := by
  rw [Fintype.sum_sum_type]
  have he : (∑ v : ↥lightTags, if tagMask v.val % 2 == 1 then 1 else 0 : ℕ) =
      ∑ p ∈ lightPairs, if pairMask p % 2 == 1 then 1 else 0 := by
    rw [sum_coe_sort lightTags (fun v => if tagMask v % 2 == 1 then 1 else 0),lightTags,
      sum_image lightPairs_inj]
    simp only [tagMask_eq]
  simp only [fixed18,he]
  decide +kernel

private theorem fixed_light18 :
    ∀ a b : Fin 7, 0 < b → a ≤ b → pairMask (a,b) % 2 = 1 →
    ∀ i, rounded (lightBook (pairMask (a,b)) false i) 1 false = 0 := by decide +kernel

theorem fixed18_zero {r : Profile15} (h : fixed18 r = true) (i : Fin 16) :
    rates16 r 1 false i = 0 := by
  cases r with
  | inl v =>
    obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp v.property
    simp only [rates16,bookEntry,← he,tagMask_eq]
    simp only [fixed18,← he,tagMask_eq,beq_iff_eq] at h
    exact fixed_light18 a b (mem_filter.mp hp).2.2 (mem_filter.mp hp).2.1 h i
  | inr t =>
    change t.1 = true at h
    simp only [rates16,bookEntry,h,Bool.true_eq_false,false_and,if_false]
    decide +kernel

def rule18 (g : ℕ) (F : Frame) :=
  basicRule F (decodeQ16 (g/2%280)) (g%2) mainW main_small

lemma multiplier18 (g : ℕ) (F : Frame) (z : Grid) :
    multiplier7 1 ((rule18 g F).x z) ((rule18 g F).y z) = 154 - cut18 g F z := by
  unfold multiplier7 cut18 rule18
  by_cases h : g%2 = 0 <;> simp [basicRule,h,denom7]

def tariff18 (g : ℕ) (F : Frame) (r : Profile15) : Price :=
  (priceTable (rule18 g F) mainW rates16).rest r

lemma tariff18_eq {g h : ℕ} {F : Frame} {z : Grid} {r : Profile15}
    (he : fixed18 r = true ∨ cut18 g F z = cut18 h F z) :
    tariff18 g F r z = tariff18 h F r z := by
  funext n
  simp only [tariff18,priceTable,Hinges.cost,Rates.prices]
  apply sum_congr rfl
  intro k _
  by_cases hk : k = 1
  · subst k
    rcases he with hf|he
    · simp only [fixed18_zero hf,zero_mul]
    · simp only [multiplier18,he]
  · simp only [mainW,if_neg hk,mul_zero]

lemma peak_congr18 {F : Frame} {P Q : Price} (h : ∀ z ∈ F.active, P z = Q z)
    (p : Places) : rawPeak F 12 9 P p = rawPeak F 12 9 Q p := by
  apply sup_congr rfl
  intro q _
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  let S := leadingSite F p
  let k := vertexCode p
  have hw (z) (hz : z ∈ F.active) : weighted S 0 k P u v z = weighted S 0 k Q u v z := by
    funext n
    simp only [weighted,OddCoverInteger.scale,h z hz]
  have hc : candidate F (weighted S 0 k P u v) q.1 u v =
      candidate F (weighted S 0 k Q u v) q.1 u v := by
    funext a
    apply congrArg₂ Nat.add
    · exact sum_congr rfl fun z hz => congrFun (hw z hz) _
    · apply sup_congr rfl
      intro z hz
      simp only [OddCoverInteger.jump,hw z hz]
  simp only [OddCoverInteger.first,coarse,S,k] at hc ⊢
  rw [hc]

def continuation18 (g : ℕ) (r : Profile15) (p : Places) :=
  let F := frame16 (g/560)
  rawPeak F 12 9 (tariff18 g F r) p

/-- At most 207 × 27 + 6 × 12 = 5661 tables suffice for the 39 continuation
prices over all 504 groups. For fixed profiles the canonical input has
zero discount. Its code need not occur in the original group list. -/
theorem reuse18 {g : ℕ} (hg : g ∈ groups17) (r : Profile15) (p : Places) :
    continuation18 g r p =
      if fixed18 r then continuation18 (560 * (g/560)) r p
      else continuation18 (rep18 g) r p := by
  obtain ⟨_,he,hcut⟩ := representative18 hg
  unfold continuation18
  split
  · rw [show 560 * (g/560) / 560 = g/560 by omega]
    exact peak_congr18 (fun z _ => tariff18_eq (Or.inl (by assumption))) p
  · rw [he]
    exact peak_congr18 (fun z hz => tariff18_eq (Or.inr (hcut z hz))) p

def pooled18 (g : ℕ) (p : Places) :=
  let F := frame16 (g/560)
  rawShort F 12 9 (firstPrice false mainW) (decodeQ16 (g/2%280)) p +
    rawPeak F 12 9 (firstPrice true mainW) p +
    (∑ r, if fixed18 r then continuation18 (560*(g/560)) r p
      else continuation18 (rep18 g) r p) + tailBill F.active.card 12 9 1377820778

theorem pooled18_eq {g : ℕ} (hg : g ∈ groups17) (p : Places) :
    pooled18 g p = baseTable rates16 (g/560) (g/2%280) (g%2) p := by
  simp only [pooled18,← reuse18 hg,baseTable,baseCostN,rawPrior,massTable_center17]
  rfl

theorem costCaps18 : CostCaps17 rates16 ↔
    ∀ g ∈ groups17, ∀ p : Places, pooled18 g p ≤ ceilingCost g p := by
  constructor <;> intro h g hg p
  · rw [pooled18_eq hg]
    exact h g hg p
  · rw [← pooled18_eq hg]
    exact h g hg p

/-- A table address consists of a continuation profile and either the
representative of the discount class or the zero-discount shape code. -/
def keys18 (r : Profile15) : Finset ℕ :=
  if fixed18 r then (range 6).image (560 * ·) else reps18.toFinset

def address18 (g : ℕ) (r : Profile15) :=
  if fixed18 r then 560*(g/560) else rep18 g

lemma continuation_address18 (g : ℕ) (r : Profile15) (p : Places) :
    continuation18 (address18 g r) r p =
      if fixed18 r then continuation18 (560*(g/560)) r p
      else continuation18 (rep18 g) r p := by
  unfold address18
  split <;> rfl

theorem address18_mem {g : ℕ} (hg : g ∈ groups17) (r : Profile15) :
    address18 g r ∈ keys18 r := by
  have hg' : g < 3360 := members_lt hg
  unfold address18 keys18
  split
  · exact mem_image.mpr ⟨g/560,mem_range.mpr (by omega),rfl⟩
  · exact List.mem_toFinset.mpr (representative18 hg).1

attribute [local irreducible] reps18 groups17

def tables18 : Finset (Σ _ : Profile15, ℕ) := univ.sigma keys18

private lemma table_count18 {R : Type} [Fintype R] (c : R → Bool) (S T : Finset ℕ)
    (hr : Fintype.card R = 39) (hc : (∑ r, if c r then 1 else 0 : ℕ) = 12)
    (hs : S.card = 6) (ht : T.card = 207) :
    (univ.sigma (α := fun _ : R => ℕ) fun r => if c r then S else T).card = 5661 := by
  have he (r : R) :
      (if c r then S else T).card + 201 * (if c r then 1 else 0) = 207 := by
    split <;> simp only [hs,ht]
  have h := sum_congr (s₁ := univ) rfl (fun r _ => he r)
  rw [sum_add_distrib,← mul_sum,hc,sum_const,card_univ,hr,smul_eq_mul] at h
  rw [card_sigma]
  omega

theorem tables18_count : tables18.card = 5661 := by
  exact table_count18 fixed18 ((range 6).image (560 * ·)) reps18.toFinset
    profiles_card fixed18_count (by decide +kernel)
    ((List.toFinset_card_of_nodup reps18_nodup).trans reps18_counts.1)

/-- Sufficiency and necessity of the smaller collection of upper bounds.
The sum still uses the original low mark, the high maximum and one tail. -/
def TableCaps18 : Prop :=
  ∃ B : Profile15 → ℕ → Places → ℕ,
    (∀ r, ∀ j ∈ keys18 r, ∀ p, continuation18 j r p ≤ B r j p) ∧
    ∀ g ∈ groups17, ∀ p : Places,
      let F := frame16 (g/560)
      rawShort F 12 9 (firstPrice false mainW) (decodeQ16 (g/2%280)) p +
        rawPeak F 12 9 (firstPrice true mainW) p +
        (∑ r, B r (address18 g r) p) + tailBill F.active.card 12 9 1377820778 ≤ ceilingCost g p

theorem tables18_iff : CostCaps17 rates16 ↔ TableCaps18 := by
  rw [costCaps18]
  constructor
  · intro h
    refine ⟨fun r j p => continuation18 j r p,fun _ _ _ _ => le_rfl,?_⟩
    intro g hg p
    simpa only [pooled18,continuation_address18] using h g hg p
  · rintro ⟨B,hb,ht⟩ g hg p
    refine le_trans ?_ (ht g hg p)
    refine Nat.add_le_add (Nat.add_le_add le_rfl (sum_le_sum fun r _ => ?_)) le_rfl
    rw [← continuation_address18]
    exact hb r _ (address18_mem hg r) p

end
end OddCoverPacked
#print axioms OddCoverPacked.reps18_counts
#print axioms OddCoverPacked.representative18
#print axioms OddCoverPacked.unique18
#print axioms OddCoverPacked.same_rep18
#print axioms OddCoverPacked.fixed18_count
#print axioms OddCoverPacked.reuse18
#print axioms OddCoverPacked.costCaps18
#print axioms OddCoverPacked.tables18_count
#print axioms OddCoverPacked.tables18_iff
