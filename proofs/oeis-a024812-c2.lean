import OMAStatements.S_oeis_a024812_c2
import Mathlib

-- Proof of the A024812 edition (oeis-a024812-c2).
-- Part (i): the merged disproof of oeis-a024812 (@Volkopat, PR #24156; proof revisions #37278,
-- #54396, #124097 named in its header), copied unchanged except that its namespace is now A024812c2Proof, it opens the
-- edition's namespace, and its final theorem `OMA.disproof` is renamed `parent_main`. Its own header
-- comment follows unchanged.
-- Part (ii): Jeffery's formula, following Hriday Rungta's proof in OEIS A024813; not taken from the
-- parent proof.
-- Part (iii): Barker's g.f. fails, from (ii) and linear bounds on cot; the edition's own argument.

namespace A024812c2Proof

/-!
Michal Buran recorded the counterexample to Colin Barker's recurrence in OEIS A024812.
The original Lean disproof is PR #24156, with earlier proof revisions #37278, #54396
and #124097. We keep the finite preimage count and certify its floor table by rational
interval arithmetic applied directly to Mathlib's sine and cosine error bounds.
-/

open OMA.S_oeis_a024812_c2

private noncomputable def cotVal (m : ℕ) : ℝ :=
  Real.cos (Real.pi / (2 * (m : ℝ))) / Real.sin (Real.pi / (2 * (m : ℝ)))

private def tab : List ℕ :=
  [0, 0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 8, 8, 9, 10, 10, 11, 12, 12, 13, 13, 14, 15, 15,
   16, 17, 17, 18, 19, 19, 20, 20, 21, 22, 22, 23, 24, 24, 25, 26, 26, 27, 27, 28, 29, 29,
   30, 31, 31, 32, 33, 33, 34, 35]


private def lo (m : ℕ) : ℚ := 3.14159 / (2 * m)
private def hi (m : ℕ) : ℚ := 3.14160 / (2 * m)

set_option maxRecDepth 8192 in
private lemma rows : ∀ m ∈ Finset.Icc 3 55,
    let n : ℚ := tab.getD m 0
    let l := lo m
    let u := hi m
    n * (u - l^3/6 + u^5/100) ≤ 1 - u^2/2 ∧
      1 - l^2/2 + u^4*(5/96) < (n+1)*(l-u^3/6) := by decide +kernel

private lemma floor_cotVal_eq {m : ℕ} (hm1 : 1 ≤ m) (hm55 : m ≤ 55) :
    ⌊cotVal m⌋ = (tab.getD m 0 : ℤ) := by
  by_cases h1 : m = 1
  · subst m; simp [cotVal, tab]
  by_cases h2 : m = 2
  · subst m
    norm_num [cotVal, tab, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity : Real.sqrt 2 / 2 ≠ 0)]
  have hm3 : 3 ≤ m := by omega
  have hm : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  let x := Real.pi / (2 * m)
  let l : ℝ := lo m
  let u : ℝ := hi m
  let n : ℕ := tab.getD m 0
  have hl : 0 ≤ l := by dsimp [l, lo]; positivity
  have hden : (0 : ℝ) < 2*m := by linarith
  have hlx : l ≤ x := by
    dsimp [l, lo, x]
    push_cast
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_d6]) hden.le
  have hxu : x ≤ u := by
    dsimp [u, hi, x]
    push_cast
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d4]) hden.le
  have hx : 0 < x := div_pos Real.pi_pos hden
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_pos hx, div_le_one hden]
    linarith [Real.pi_lt_d4]
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by
    rw [abs_of_pos hx] at hx1; linarith [Real.pi_gt_three])
  have sb := (abs_le.mp (Real.sin_bound hx1)).2
  have cb := (abs_le.mp (Real.cos_bound hx1)).2
  rw [abs_of_pos hx] at sb cb
  have lowSin : l-u^3/6 ≤ Real.sin x := calc
    _ ≤ x-x^3/6 := by gcongr
    _ ≤ _ := Real.sin_ge_sub_cube hx.le
  have highSin : Real.sin x ≤ u-l^3/6+u^5/100 := calc
    _ ≤ x-x^3/6+x^5/100 := by linarith
    _ ≤ _ := by gcongr
  have lowCos : 1-u^2/2 ≤ Real.cos x := calc
    _ ≤ 1-x^2/2 := by gcongr
    _ ≤ _ := Real.one_sub_sq_div_two_le_cos
  have highCos : Real.cos x ≤ 1-l^2/2+u^4*(5/96) := calc
    _ ≤ 1-x^2/2+x^4*(5/96) := by linarith
    _ ≤ _ := by gcongr
  obtain ⟨r₁,r₂⟩ := rows m (Finset.mem_Icc.mpr ⟨hm3, hm55⟩)
  have lower : (n : ℝ)*(u-l^3/6+u^5/100) ≤ 1-u^2/2 := by
    dsimp [n,u,l]; exact_mod_cast r₁
  have upper : 1-l^2/2+u^4*(5/96) < ((n : ℝ)+1)*(l-u^3/6) := by
    have h := (Rat.cast_lt (K := ℝ)).2 r₂
    push_cast at h
    exact h
  apply Int.floor_eq_iff.mpr
  change ((n : ℤ) : ℝ) ≤ Real.cos x / Real.sin x ∧ Real.cos x / Real.sin x < ((n : ℤ) : ℝ)+1
  push_cast
  exact ⟨(le_div_iff₀ hs).mpr ((mul_le_mul_of_nonneg_left highSin (Nat.cast_nonneg n)).trans
    (lower.trans lowCos)), (div_lt_iff₀ hs).mpr (highCos.trans_lt (upper.trans_le
    (mul_le_mul_of_nonneg_left lowSin (by positivity))))⟩

-- From m = 56 on, a single quadratic bound suffices.
private lemma tail {m : ℕ} (hm : 56 ≤ m) : 35 ≤ ⌊cotVal m⌋ := by
  let x := Real.pi / (2 * (m : ℝ))
  have hm' : (56 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < x := by unfold x; positivity
  have hu : x ≤ 9/320 := by
    unfold x
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2*m)]
    linarith [Real.pi_lt_d4]
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_gt_three])
  apply Int.le_floor.mpr
  change ((35 : ℤ) : ℝ) ≤ Real.cos x / Real.sin x
  rw [le_div_iff₀ hs]
  push_cast
  nlinarith [Real.sin_le hx.le,Real.one_sub_sq_div_two_le_cos (x := x)]

private def preim (n : ℕ) : Finset ℕ := (Finset.Icc 1 55).filter fun m => tab.getD m 0 = n

private abbrev hit (n : ℕ) := 1 ≤ n ∧ (preim n).card = 1

private lemma hits {n : ℕ} (hn : n ≤ 34) : HasUniqueCotPreimage n ↔ hit n := by
  have hm (m : ℕ) : m ∈ preim n ↔ 1 ≤ m ∧ ⌊cotVal m⌋ = (n : ℤ) := by
    simp only [preim,Finset.mem_filter,Finset.mem_Icc]
    by_cases h : 1 ≤ m ∧ m ≤ 55
    · rw [floor_cotVal_eq h.1 h.2]
      omega
    · by_cases h' : 1 ≤ m
      · have := tail (m := m) (by omega)
        omega
      · omega
  simp only [hit,Finset.card_eq_one_iff_existsUnique,hm,HasUniqueCotPreimage,cotVal]

private lemma term (k v : ℕ) (h : v ≤ 34 ∧ hit v ∧ ((Finset.range v).filter hit).card = k-1) :
    a024812 k = v := by
  classical
  have hc : Nat.count HasUniqueCotPreimage v = k-1 := by
    rw [Nat.count_eq_card_filter_range,← h.2.2]
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_congr_right fun hj => hits (by omega)
  rw [a024812,← hc]
  exact Nat.nth_count ((hits h.1).mpr h.2.1)

theorem parent_main :
    ¬ ∀ n : ℕ, 5 ≤ n → a024812 n + a024812 (n - 4) = a024812 (n - 1) + a024812 (n - 3) := by
  intro h
  have e := h 15 (by decide)
  norm_num at e
  rw [term 15 34 (by decide),term 11 25 (by decide),
      term 14 32 (by decide),term 12 28 (by decide)] at e
  omega

/-! ## Part (ii): Jeffery's formula -/

namespace Jeffery

open OMA.S_oeis_a024812_c2


noncomputable def g (x : ℝ) : ℝ := Real.cos (Real.pi / (2 * x)) / Real.sin (Real.pi / (2 * x))

noncomputable def D (x : ℝ) : ℝ := (Real.pi / (2 * x ^ 2)) / Real.sin (Real.pi / (2 * x)) ^ 2

lemma theta_pos {x : ℝ} (hx : 0 < x) : 0 < Real.pi / (2 * x) := by positivity

lemma sin_theta_pos {x : ℝ} (hx : 1 ≤ x) : 0 < Real.sin (Real.pi / (2 * x)) := by
  apply Real.sin_pos_of_pos_of_lt_pi (theta_pos (by linarith))
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

lemma hasDerivAt_g {x : ℝ} (hx : 1 ≤ x) : HasDerivAt g (D x) x := by
  have hx0 : x ≠ 0 := by positivity
  have hh : HasDerivAt (fun y : ℝ => Real.pi / (2 * y)) (-(Real.pi / (2 * x ^ 2))) x := by
    have h2 := (((hasDerivAt_id x).const_mul 2).inv (by simpa using hx0)).const_mul Real.pi
    have e : (fun y : ℝ => Real.pi / (2 * y)) = fun y => Real.pi * (2 * id y)⁻¹ := by
      funext y; simp [div_eq_mul_inv]
    rw [e]
    refine h2.congr_deriv ?_
    simp only [id]
    field_simp
  have hs := sin_theta_pos hx
  have hc := (Real.hasDerivAt_cos _).comp x hh
  have hsn := (Real.hasDerivAt_sin _).comp x hh
  have := hc.div hsn hs.ne'
  unfold g D
  refine this.congr_deriv ?_
  have h1 := Real.sin_sq_add_cos_sq (Real.pi / (2 * x))
  simp only [Function.comp]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination ((Real.pi / (2 * x ^ 2)) * Real.sin (Real.pi / (2 * x)) ^ 2) * h1

lemma D_gt {x : ℝ} (hx : 1 ≤ x) : 5 / 8 < D x := by
  set t := Real.pi / (2 * x) with ht
  have htp : 0 < t := theta_pos (by linarith)
  have hs := sin_theta_pos hx
  rw [← ht] at hs
  have hst : Real.sin t < t := Real.sin_lt htp
  have hD : D x = 2 * t ^ 2 / (Real.pi * Real.sin t ^ 2) := by
    unfold D; rw [← ht, ht]; field_simp
  rw [hD, lt_div_iff₀ (by positivity)]
  have : Real.sin t ^ 2 < t ^ 2 := by nlinarith
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

lemma D_lt {x : ℝ} (hx : 2 ≤ x) : D x < 1 := by
  set t := Real.pi / (2 * x) with ht
  have htp : 0 < t := theta_pos (by linarith)
  have hs := sin_theta_pos (by linarith : (1:ℝ) ≤ x)
  rw [← ht] at hs
  have ht4 : t ≤ Real.pi / 4 := by
    rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have ht1 : t ≤ 1 := by linarith [Real.pi_lt_d2]
  have hst : t - t ^ 3 / 4 < Real.sin t := by
    have := Real.sin_gt_sub_cube htp; nlinarith [pow_pos htp 3]
  have hD : D x = 2 * t ^ 2 / (Real.pi * Real.sin t ^ 2) := by
    unfold D; rw [← ht, ht]; field_simp
  rw [hD, div_lt_iff₀ (by positivity)]
  -- sin t > t * c with c = 1 - π²/64 ≥ 0.84
  have hc : t * (1 - (Real.pi / 4) ^ 2 / 4) ≤ t - t ^ 3 / 4 := by
    have : t ^ 2 ≤ (Real.pi / 4) ^ 2 := by gcongr
    nlinarith
  have hcpos : (0.84 : ℝ) ≤ 1 - (Real.pi / 4) ^ 2 / 4 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h84 : t * 0.84 < Real.sin t := by nlinarith
  have : (t * 0.84) ^ 2 < Real.sin t ^ 2 := by nlinarith
  nlinarith [Real.pi_gt_d2]

lemma step_bounds {x : ℝ} (hx : 1 ≤ x) : 5 / 8 < g (x + 1) - g x ∧ (2 ≤ x → g (x + 1) - g x < 1) := by
  have hcont : ContinuousOn g (Set.Icc x (x + 1)) := fun y hy =>
    (hasDerivAt_g (by linarith [hy.1])).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g D (by linarith : x < x + 1) hcont
    (fun y hy => hasDerivAt_g (by linarith [hy.1]))
  rw [show x + 1 - x = 1 by ring, div_one] at hcd
  rw [← hcd]
  exact ⟨D_gt (by linarith [hc.1]), fun h2 => D_lt (by linarith [hc.1])⟩


lemma f_eq (m : ℕ) : f m = ⌊g m⌋ := rfl

lemma g_one : g 1 = 0 := by
  simp [g, mul_one, Real.cos_pi_div_two]

lemma g_two : g 2 = 1 := by
  have : Real.pi / (2 * 2) = Real.pi / 4 := by ring
  rw [g, this, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self]
  positivity

lemma f_one : f 1 = 0 := by rw [f_eq]; push_cast; rw [g_one]; simp

lemma f_two : f 2 = 1 := by rw [f_eq]; push_cast; rw [g_two]; simp

lemma g_step {m : ℕ} (hm : 1 ≤ m) :
    5 / 8 < g ((m + 1 : ℕ) : ℝ) - g m ∧ (2 ≤ m → g ((m + 1 : ℕ) : ℝ) - g m < 1) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h1, h2⟩ := step_bounds hm'
  push_cast
  exact ⟨h1, fun h => h2 (by exact_mod_cast h)⟩

lemma f_le_succ {m : ℕ} (hm : 1 ≤ m) : f m ≤ f (m + 1) := by
  rw [f_eq, f_eq]
  exact Int.floor_mono (by linarith [(g_step hm).1])

lemma f_succ_le {m : ℕ} (hm : 1 ≤ m) : f (m + 1) ≤ f m + 1 := by
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    rw [f_one, f_two]; norm_num
  rw [f_eq, f_eq]
  have := (g_step hm).2 h
  have : ⌊g ((m + 1 : ℕ) : ℝ)⌋ ≤ ⌊g m + 1⌋ := Int.floor_mono (by linarith)
  rw [Int.floor_add_one] at this
  exact this

lemma f_lt_add_two {m : ℕ} (hm : 1 ≤ m) : f m < f (m + 2) := by
  have h1 := (g_step hm).1
  have h2 := (g_step (by omega : 1 ≤ m + 1)).1
  rw [f_eq, f_eq]
  have : g m + 1 ≤ g ((m + 2 : ℕ) : ℝ) := by
    have e : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [e] at h2
    linarith
  have := Int.floor_mono this
  rw [Int.floor_add_one] at this
  omega

lemma f_mono {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : f m ≤ f n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih => exact ih.trans (f_le_succ (by omega))

lemma f_strict {m n : ℕ} (hm : 1 ≤ m) (h : m + 2 ≤ n) : f m < f n :=
  (f_lt_add_two hm).trans_le (f_mono (by omega) h)

lemma f_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ f m := f_one ▸ f_mono le_rfl hm

lemma f_grow {m : ℕ} (hm : 1 ≤ m) : f m + 5 ≤ f (m + 8) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h8 : g m + 5 < g ((m + 8 : ℕ) : ℝ) := by
    have s0 := (step_bounds (x := (m : ℝ)) (by linarith)).1
    have s1 := (step_bounds (x := (m : ℝ) + 1) (by linarith)).1
    have s2 := (step_bounds (x := (m : ℝ) + 2) (by linarith)).1
    have s3 := (step_bounds (x := (m : ℝ) + 3) (by linarith)).1
    have s4 := (step_bounds (x := (m : ℝ) + 4) (by linarith)).1
    have s5 := (step_bounds (x := (m : ℝ) + 5) (by linarith)).1
    have s6 := (step_bounds (x := (m : ℝ) + 6) (by linarith)).1
    have s7 := (step_bounds (x := (m : ℝ) + 7) (by linarith)).1
    norm_num [add_assoc] at s0 s1 s2 s3 s4 s5 s6 s7
    push_cast
    linarith
  rw [f_eq, f_eq]
  have := Int.floor_mono h8.le
  rw [show (5 : ℝ) = ((5 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast] at this
  exact this

/-- The unique-preimage condition at a value `f m` where `f` climbs right after `m`. -/
lemma unique_iff {m : ℕ} (hm : 2 ≤ m) (hup : f m < f (m + 1)) :
    HasUniqueCotPreimage (f m).toNat ↔ IsA024813 m := by
  have h0 := f_nonneg (by omega : 1 ≤ m)
  have hcast : (((f m).toNat : ℕ) : ℤ) = f m := Int.toNat_of_nonneg h0
  have hf1 : 1 ≤ f m := f_two ▸ f_mono (by norm_num) hm
  constructor
  · rintro ⟨-, j, -, hj⟩
    refine ⟨hm, ?_, hup⟩
    rcases lt_or_eq_of_le (f_mono (by omega : 1 ≤ m - 1) (Nat.sub_le m 1)) with h | h
    · exact h
    exfalso
    have a1 := hj m ⟨by omega, by rw [hcast]; rfl⟩
    have a2 := hj (m - 1) ⟨by omega, by rw [hcast, ← h]; rfl⟩
    omega
  · rintro ⟨-, hlt, -⟩
    refine ⟨by omega, m, ⟨by omega, by rw [hcast]; rfl⟩, ?_⟩
    rintro j ⟨hj1, hj⟩
    change f j = _ at hj
    rw [hcast] at hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := f_mono hj1 (by omega : j ≤ m - 1)
      omega
    · have := f_mono (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ j)
      omega

open Classical in
lemma count_eq {m : ℕ} (hm : 1 ≤ m) :
    Nat.count HasUniqueCotPreimage (f m).toNat = Nat.count IsA024813 m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [f_one]
    simp only [Int.toNat_zero, Nat.count_zero, Nat.count_succ]
    simp [IsA024813]
  | succ m hm ih =>
    rw [Nat.count_succ]
    have hle := f_le_succ hm
    have hle2 := f_succ_le hm
    rcases eq_or_lt_of_le hle with h | h
    · have hB : ¬ IsA024813 m := fun hB => by have := hB.2.2; omega
      rw [← h, ih, if_neg hB, add_zero]
    · have e : f (m + 1) = f m + 1 := by omega
      have h0 := f_nonneg hm
      rw [e, show (f m + 1).toNat = (f m).toNat + 1 by omega, Nat.count_succ, ih]
      congr 1
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · obtain rfl : m = 1 := by omega
        have hU : ¬ HasUniqueCotPreimage (f 1).toNat := by
          rw [f_one]; rintro ⟨h, -⟩; simp at h
        have hB : ¬ IsA024813 1 := fun hB => by have := hB.1; omega
        rw [if_neg hU, if_neg hB]
      · rw [if_congr (unique_iff h2 h) rfl rfl]

open Classical in
lemma telescope {m : ℕ} (hm : 1 ≤ m) :
    2 * f m - m - Nat.count IsA024813 (m + 1) = if f (m + 1) = f m then 0 else -1 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hB0 : ¬ IsA024813 0 := fun hB => by have := hB.1; omega
    have hB1 : ¬ IsA024813 1 := fun hB => by have := hB.1; omega
    rw [Nat.count_succ, Nat.count_succ, Nat.count_zero, if_neg hB0, if_neg hB1, f_one, f_two]
    norm_num
  | succ m hm ih =>
    rw [Nat.count_succ]
    have a1 := f_le_succ hm
    have a2 := f_succ_le hm
    have b1 := f_le_succ (by omega : 1 ≤ m + 1)
    have b2 := f_succ_le (by omega : 1 ≤ m + 1)
    have c := f_lt_add_two hm
    have hiff : IsA024813 (m + 1) ↔ f m < f (m + 1) ∧ f (m + 1) < f (m + 1 + 1) := by
      simp [IsA024813]; omega
    by_cases h1 : f (m + 1) = f m
    · rw [if_pos h1] at ih
      have hB : ¬ IsA024813 (m + 1) := by rw [hiff]; omega
      have h2 : f (m + 1 + 1) ≠ f (m + 1) := by
        have : f (m + 2) = f (m + 1 + 1) := rfl
        omega
      rw [if_neg hB, if_neg h2]
      push_cast
      omega
    · rw [if_neg h1] at ih
      by_cases h2 : f (m + 1 + 1) = f (m + 1)
      · have hB : ¬ IsA024813 (m + 1) := by rw [hiff]; omega
        rw [if_neg hB, if_pos h2]
        push_cast
        omega
      · have hB : IsA024813 (m + 1) := by rw [hiff]; omega
        rw [if_pos hB, if_neg h2]
        push_cast
        omega

open Classical in
lemma infinite_B : {m : ℕ | IsA024813 m}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  have hgrow : ∀ j : ℕ, 5 * (j : ℤ) ≤ f (1 + 8 * j) := by
    intro j
    induction j with
    | zero => simp [f_one]
    | succ j ih =>
      have := f_grow (m := 1 + 8 * j) (by omega)
      rw [show 1 + 8 * (j + 1) = 1 + 8 * j + 8 by ring]
      push_cast
      omega
  have hcount : ∀ n, Nat.count IsA024813 n ≤ M + 1 := by
    intro n
    rw [Nat.count_eq_card_filter_range]
    calc ((Finset.range n).filter IsA024813).card ≤ (Finset.range (M + 1)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter] at hx
          simpa [Nat.lt_succ_iff] using hM hx.2
      _ = M + 1 := Finset.card_range _
  have j := M + 2
  have t := telescope (m := 1 + 8 * (M + 2)) (by omega)
  have hc := hcount (1 + 8 * (M + 2) + 1)
  have hg := hgrow (M + 2)
  split_ifs at t <;> push_cast at t hg <;> omega

open Classical in
theorem jeffery (k : ℕ) (hk : 1 ≤ k) : (a024812 k : ℚ) = ((A024813 k : ℚ) + k - 1) / 2 := by
  set b := Nat.nth IsA024813 (k - 1) with hb
  have hBb : IsA024813 b := Nat.nth_mem_of_infinite infinite_B _
  have hcb : Nat.count IsA024813 b = k - 1 := Nat.count_nth_of_infinite infinite_B _
  have hb1 : 1 ≤ b := by have := hBb.1; omega
  have hup : f b < f (b + 1) := hBb.2.2
  have hU : HasUniqueCotPreimage (f b).toNat := (unique_iff hBb.1 hup).2 hBb
  have hcU := count_eq hb1
  have ha : a024812 k = (f b).toNat := by
    rw [a024812, ← hcb, ← hcU]
    exact Nat.nth_count hU
  have t := telescope hb1
  rw [if_neg (by omega), Nat.count_succ, if_pos hBb, hcb] at t
  have h0 := f_nonneg hb1
  have hA : A024813 k = b := rfl
  rw [ha, hA]
  have key : (2 : ℤ) * (f b).toNat = b + k - 1 := by
    rw [Int.toNat_of_nonneg h0]; push_cast at t; omega
  have key' : (2 : ℚ) * (f b).toNat = b + k - 1 := by exact_mod_cast key
  linarith

/-! ## Part (iii): Barker's g.f. fails -/

lemma g_upper {x : ℝ} (hx : 2 ≤ x) : g x < 2 * x / Real.pi := by
  set t := Real.pi / (2 * x) with ht
  have htp : 0 < t := theta_pos (by linarith)
  have hs := sin_theta_pos (by linarith : (1:ℝ) ≤ x)
  rw [← ht] at hs
  have ht2 : t < Real.pi / 2 := by
    rw [ht, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have htan := Real.lt_tan htp ht2
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht2⟩
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at htan
  have e : 2 * x / Real.pi = 1 / t := by rw [ht]; field_simp
  unfold g
  rw [← ht, e, div_lt_div_iff₀ hs htp]
  linarith

lemma g_lower {x : ℝ} (hx : 2 ≤ x) : 2 * x / Real.pi - 1 < g x := by
  set t := Real.pi / (2 * x) with ht
  have htp : 0 < t := theta_pos (by linarith)
  have hs := sin_theta_pos (by linarith : (1:ℝ) ≤ x)
  rw [← ht] at hs
  have ht4 : t ≤ Real.pi / 4 := by
    rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have ht1 : t < 1 := by linarith [Real.pi_lt_d2]
  have hsin : Real.sin t ≤ t := Real.sin_le htp.le
  have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have e : 2 * x / Real.pi = 1 / t := by rw [ht]; field_simp
  unfold g
  rw [← ht, e, lt_div_iff₀ hs]
  have h1 : (1 / t - 1) * Real.sin t ≤ (1 / t - 1) * t := by
    apply mul_le_mul_of_nonneg_left hsin
    rw [sub_nonneg, le_div_iff₀ htp]; linarith
  have h2 : (1 / t - 1) * t = 1 - t := by field_simp
  nlinarith

open Classical in
/-- Bounds on A024812(k): `2(k-1) < (4 - π) a(k) < 2(k-1) + 2π`. -/
lemma a_bounds (k : ℕ) (hk : 1 ≤ k) :
    2 * ((k : ℝ) - 1) < (4 - Real.pi) * a024812 k ∧
      (4 - Real.pi) * a024812 k < 2 * ((k : ℝ) - 1) + 2 * Real.pi := by
  set b := Nat.nth IsA024813 (k - 1) with hb
  have hBb : IsA024813 b := Nat.nth_mem_of_infinite infinite_B _
  have hcb : Nat.count IsA024813 b = k - 1 := Nat.count_nth_of_infinite infinite_B _
  have hb1 : 1 ≤ b := by have := hBb.1; omega
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hBb.1
  have hup : f b < f (b + 1) := hBb.2.2
  have hU : HasUniqueCotPreimage (f b).toNat := (unique_iff hBb.1 hup).2 hBb
  have ha : a024812 k = (f b).toNat := by
    rw [a024812, ← hcb, ← count_eq hb1]
    exact Nat.nth_count hU
  have t := telescope hb1
  rw [if_neg (by omega), Nat.count_succ, if_pos hBb, hcb] at t
  have h0 := f_nonneg hb1
  have key : (2 : ℤ) * (f b).toNat = b + k - 1 := by
    rw [Int.toNat_of_nonneg h0]; push_cast at t; omega
  have key' : (2 : ℝ) * (f b).toNat = b + k - 1 := by exact_mod_cast key
  have hfr : ((f b).toNat : ℝ) = (f b : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  have hfl := Int.floor_le (g b)
  have hfu := Int.lt_floor_add_one (g b)
  rw [← f_eq] at hfl hfu
  have gu := g_upper hb2
  have gl := g_lower hb2
  have hpi := Real.pi_pos
  rw [ha, hfr]
  rw [lt_div_iff₀ hpi] at gu
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hpi] at gl
  rw [hfr] at key'
  constructor <;> nlinarith

theorem gf_fails :
    ¬ (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a024812 n : ℚ)) *
        ((PowerSeries.X - 1) ^ 2 * (PowerSeries.X ^ 2 + PowerSeries.X + 1)) =
      PowerSeries.X * (PowerSeries.X ^ 15 - PowerSeries.X ^ 14 + 3 * PowerSeries.X ^ 2 +
        2 * PowerSeries.X + 2)) := by
  intro H
  set A : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a024812 n : ℚ) with hA
  have hpoly : ((PowerSeries.X - 1) ^ 2 * (PowerSeries.X ^ 2 + PowerSeries.X + 1) : PowerSeries ℚ) =
      PowerSeries.X ^ 4 - PowerSeries.X ^ 3 - PowerSeries.X ^ 1 + 1 := by ring
  have hrhs : (PowerSeries.X * (PowerSeries.X ^ 15 - PowerSeries.X ^ 14 + 3 * PowerSeries.X ^ 2 +
        2 * PowerSeries.X + 2) : PowerSeries ℚ) =
      PowerSeries.X ^ 16 - PowerSeries.X ^ 15 + 3 * PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 2 +
        2 * PowerSeries.X ^ 1 := by ring
  rw [hpoly, hrhs] at H
  -- the recurrence from n = 17 on
  have hrec : ∀ n : ℕ, 17 ≤ n → A n - A (n - 1) - A (n - 3) + A (n - 4) = 0 := by
    intro n hn
    have h := congrArg (PowerSeries.coeff n) H
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mk, PowerSeries.coeff_X_pow] at h
    have k3 : PowerSeries.coeff (n - 3) (3 : PowerSeries ℚ) = 0 := by
      rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C, if_neg (by omega)]
    have k2 : PowerSeries.coeff (n - 2) (2 : PowerSeries ℚ) = 0 := by
      rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C, if_neg (by omega)]
    have k1 : PowerSeries.coeff (n - 1) (2 : PowerSeries ℚ) = 0 := by
      rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C, if_neg (by omega)]
    have n4 : 4 ≤ n := by omega
    have n3 : 3 ≤ n := by omega
    have n2 : 2 ≤ n := by omega
    have n1 : 1 ≤ n := by omega
    have n16 : n ≠ 16 := by omega
    have n15 : n ≠ 15 := by omega
    simp only [n4, n3, n2, n1, n16, n15, if_true, if_false, k3, k2, k1] at h
    linarith
  have hAn : ∀ n : ℕ, 1 ≤ n → A n = a024812 n := fun n hn => by simp [hA]; omega
  -- a(n) - a(n-3) is constant from n = 16 on
  have hconst : ∀ j : ℕ, A (16 + j) - A (13 + j) = A 16 - A 13 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have := hrec (16 + (j + 1)) (by omega)
      rw [show 16 + (j + 1) - 1 = 16 + j by omega, show 16 + (j + 1) - 3 = 13 + (j + 1) by omega,
        show 16 + (j + 1) - 4 = 13 + j by omega] at this
      linarith
  have hlin : ∀ j : ℕ, A (16 + 3 * j) = A 16 + j * (A 16 - A 13) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hconst (3 * j + 3)
      rw [show 16 + 3 * (j + 1) = 16 + (3 * j + 3) by ring, show 13 + (3 * j + 3) = 16 + 3 * j by ring] at *
      push_cast
      linarith
  have h1000 := hlin 1000
  rw [hAn _ (by norm_num), hAn _ (by norm_num), hAn _ (by norm_num)] at h1000
  -- the constant is an integer
  set C : ℤ := (a024812 16 : ℤ) - a024812 13 with hC
  have hCq : ((a024812 16 : ℚ) - a024812 13) = (C : ℚ) := by rw [hC]; push_cast; ring
  rw [hCq] at h1000
  have hR : (a024812 (16 + 3 * 1000) : ℝ) = a024812 16 + 1000 * (C : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h1000
    push_cast at this
    linarith
  obtain ⟨l1, u1⟩ := a_bounds 16 (by norm_num)
  obtain ⟨l2, u2⟩ := a_bounds (16 + 3 * 1000) (by norm_num)
  rw [hR] at l2 u2
  push_cast at l1 u1 l2 u2
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  rcases le_or_gt C 6 with hc | hc
  · have hc' : (C : ℝ) ≤ 6 := by exact_mod_cast hc
    nlinarith
  · have hc' : (7 : ℝ) ≤ C := by exact_mod_cast hc
    nlinarith

end Jeffery

end A024812c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a024812_c2.main :=
  ⟨A024812c2Proof.parent_main, A024812c2Proof.Jeffery.jeffery, A024812c2Proof.Jeffery.gf_fails⟩
