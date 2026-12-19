import OMAStatements.S_mo_440673
import Mathlib
-- Credit: @pankajarm
open MeasureTheory Set Filter
open scoped Topology

namespace OMA.X271w3A

noncomputable def evenSpread (α : ℕ → ℝ) (j : ℕ) : ℝ := if Even j then α (j / 2) else 0

theorem evenSpread_hasSum {α : ℕ → ℝ} {A : ℝ} (h : HasSum α A) : HasSum (evenSpread α) A := by
  have := HasSum.even_add_odd (f := evenSpread α) (m := A) (m' := 0) ?_ ?_
  · simpa using this
  · have e : (fun k => evenSpread α (2 * k)) = α := by
      funext k; simp [evenSpread]
    rw [e]; exact h
  · have e : (fun k => evenSpread α (2 * k + 1)) = fun _ => 0 := by
      funext k; simp [evenSpread]
    rw [e]; exact hasSum_zero

theorem evenSpread_norm (α : ℕ → ℝ) : (fun j => ‖evenSpread α j‖) = evenSpread (fun k => ‖α k‖) := by
  funext j; unfold evenSpread; split_ifs <;> simp

theorem finite_even_sum (α β : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), evenSpread α k * β (n - k) =
      ∑ k ∈ Finset.range (n / 2 + 1), α k * β (n - 2 * k) := by
  have h1 : ∑ k ∈ Finset.range (n / 2 + 1), α k * β (n - 2 * k) =
      ∑ j ∈ (Finset.range (n / 2 + 1)).image (fun k => 2 * k), evenSpread α j * β (n - j) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl; intro k _; simp [evenSpread]
    · intro x _ y _ h; simpa using h
  rw [h1]
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
    obtain ⟨k, hk, rfl⟩ := hj
    omega
  · intro j hj hj'
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hj hj'
    have : ¬ Even j := by
      rintro ⟨k, rfl⟩
      exact hj' k (by omega) (by ring)
    simp [evenSpread, this]

theorem hasSum_even_cauchy {α β : ℕ → ℝ} {A B : ℝ} (hα : HasSum α A) (hβ : HasSum β B)
    (hα' : Summable fun k => ‖α k‖) (hβ' : Summable fun m => ‖β m‖) :
    HasSum (fun n => ∑ k ∈ Finset.range (n / 2 + 1), α k * β (n - 2 * k)) (A * B) := by
  have hs : HasSum (evenSpread α) A := evenSpread_hasSum hα
  have hn : Summable fun j => ‖evenSpread α j‖ := by
    rw [evenSpread_norm]; exact (evenSpread_hasSum hα'.hasSum).summable
  have key := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hn hβ'
  have hsum := (summable_norm_sum_mul_range_of_summable_norm hn hβ').of_norm
  rw [hs.tsum_eq, hβ.tsum_eq] at key
  rw [key]
  have e : (fun n => ∑ k ∈ Finset.range (n / 2 + 1), α k * β (n - 2 * k)) =
      fun n => ∑ k ∈ Finset.range (n + 1), evenSpread α k * β (n - k) := by
    funext n; rw [finite_even_sum]
  rw [e]; exact hsum.hasSum

open OMA.S_mo_440673

theorem hasSum_exp_series (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

theorem summable_norm_exp_series (x : ℝ) : Summable fun n : ℕ => ‖x ^ n / n.factorial‖ := by
  have := Real.summable_pow_div_factorial |x|
  refine this.congr (fun n => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow]; simp

theorem hermite_term (t z : ℝ) (n : ℕ) :
    t ^ n / n.factorial * hermite n z =
      ∑ k ∈ Finset.range (n / 2 + 1), (-t ^ 2) ^ k / k.factorial *
        ((2 * z * t) ^ (n - 2 * k) / (n - 2 * k).factorial) := by
  unfold hermite
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, div_mul_cancel₀ _ hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * k + m := ⟨n - 2 * k, by omega⟩
  have : 2 * k + m - 2 * k = m := by omega
  rw [this, pow_add, pow_mul, neg_pow (t ^ 2), mul_pow, mul_pow]
  ring

theorem hermite_hasSum (t z : ℝ) :
    HasSum (fun n : ℕ => t ^ n / n.factorial * hermite n z) (Real.exp (-t ^ 2) * Real.exp (2 * z * t)) := by
  have := hasSum_even_cauchy (hasSum_exp_series (-t ^ 2)) (hasSum_exp_series (2 * z * t))
    (summable_norm_exp_series _) (summable_norm_exp_series _)
  refine this.congr_fun (fun n => ?_)
  exact hermite_term t z n

theorem part6a {b c : ℝ} (hc : 0 < c) (x y : ℝ) :
    HasSum (fun n : ℕ => (Real.sqrt c * x) ^ n / n.factorial *
        hermite n (-b * y / (2 * Real.sqrt c))) (Real.exp (-c * x ^ 2 - b * x * y)) := by
  have h := hermite_hasSum (Real.sqrt c * x) (-b * y / (2 * Real.sqrt c))
  have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  convert h using 1
  rw [← Real.exp_add]
  congr 1
  rw [mul_pow, Real.sq_sqrt hc.le]
  field_simp
  ring


theorem laplace_pow_integrable {a : ℝ} (ha : 0 < a) (m : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ m * Real.exp (-(a * y))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (m : ℝ)) (b := a)
    (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith) one_pos ha
  refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]

theorem laplace_pow {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ m * Real.exp (-(a * y)) = m.factorial / a ^ (m + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (m : ℝ)) (b := a) one_pos
    (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith) ha
  have e : ∫ y in Ioi (0 : ℝ), y ^ m * Real.exp (-(a * y)) =
      ∫ x in Ioi (0 : ℝ), x ^ (m : ℝ) * Real.exp (-a * x ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]
  simp only [div_one] at h
  rw [e, h, Real.Gamma_nat_eq_factorial]
  rw [show -((m : ℝ) + 1) = ((-(m + 1 : ℕ) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
    zpow_neg, zpow_natCast]
  field_simp

noncomputable def coef (a b c : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (-c) ^ k / k.factorial * ((-b) ^ (n - 2 * k) / a ^ (n - 2 * k + 1))

theorem term_eq {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) (n : ℕ) :
    term a b c d n = n.factorial * coef a b c n / (-d) ^ (n + 1) := by
  have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  unfold term
  have hpt : ∀ y : ℝ, hermite n (-b * y / (2 * Real.sqrt c)) * Real.exp (-(a * y)) =
      ∑ k ∈ Finset.range (n / 2 + 1), ((n.factorial : ℝ) * ((-1) ^ k / k.factorial *
        ((-b / Real.sqrt c) ^ (n - 2 * k) / (n - 2 * k).factorial))) *
        (y ^ (n - 2 * k) * Real.exp (-(a * y))) := by
    intro y
    unfold hermite
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [show 2 * (-b * y / (2 * Real.sqrt c)) = (-b / Real.sqrt c) * y by field_simp, mul_pow]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun k _ => (laplace_pow_integrable ha _).const_mul _)]
  simp_rw [integral_const_mul, laplace_pow ha]
  unfold coef
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * k + m := ⟨n - 2 * k, by omega⟩
  have e1 : 2 * k + m - 2 * k = m := by omega
  rw [e1]
  have hsc : Real.sqrt c ^ (2 * k + m) = c ^ k * Real.sqrt c ^ m := by
    rw [pow_add, pow_mul, Real.sq_sqrt hc.le]
  rw [hsc, div_pow, neg_pow c]
  have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hsm : Real.sqrt c ^ m ≠ 0 := pow_ne_zero _ hs
  field_simp


theorem coef_scaled {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    a * coef a b c n * (-a / b) ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1), (-c * (a / b) ^ 2) ^ k / k.factorial := by
  unfold coef
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * k + m := ⟨n - 2 * k, by omega⟩
  have e1 : 2 * k + m - 2 * k = m := by omega
  rw [e1]
  have : (-a / b) ^ (2 * k + m) = (a / b) ^ (2 * k) * (-a / b) ^ m := by
    rw [pow_add, pow_mul, pow_mul, neg_div, neg_sq]
  rw [this, mul_pow, pow_mul]
  have hb' : b ≠ 0 := hb.ne'
  have ha' : a ≠ 0 := ha.ne'
  field_simp
  rw [mul_assoc, ← mul_pow, show (-b) * (-(a / b)) = a by field_simp]
  ring

theorem tendsto_part {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : d < 0) :
    Tendsto (fun n => term a b c d n * (a * (-d)) * (a * d / b) ^ n / n.factorial)
      atTop (𝓝 (Real.exp (-c * (a / b) ^ 2))) := by
  have e : (fun n => term a b c d n * (a * (-d)) * (a * d / b) ^ n / n.factorial) =
      (fun N => ∑ k ∈ Finset.range N, (-c * (a / b) ^ 2) ^ k / k.factorial) ∘ (fun n => n / 2 + 1) := by
    funext n
    simp only [Function.comp]
    rw [← coef_scaled ha hb, term_eq ha hc]
    have hd' : -d ≠ 0 := by linarith
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hd0 : d ≠ 0 := hd.ne
    rw [show a * d / b = (-a / b) * (-d) by ring, mul_pow, pow_succ]
    field_simp
  rw [e]
  refine (hasSum_exp_series _).tendsto_sum_nat.comp ?_
  exact Filter.tendsto_atTop_atTop.mpr fun N => ⟨2 * N, fun n hn => by omega⟩

theorem not_summable_term {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : d < 0) :
    ¬ Summable (term a b c d) := by
  intro hs
  have h0 := hs.tendsto_atTop_zero
  have h1 : Tendsto (fun n => (a * d / b) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop _
  have h2 : Tendsto (fun n => term a b c d n * (a * (-d)) * (a * d / b) ^ n / n.factorial)
      atTop (𝓝 0) := by
    have := (h0.mul_const (a * (-d))).mul h1
    simp only [zero_mul] at this
    refine this.congr (fun n => ?_)
    ring
  have h3 := tendsto_part ha hb hc hd
  have := tendsto_nhds_unique h3 h2
  exact (Real.exp_pos _).ne' this

theorem printed_eq {a b c d : ℝ} (hc : 0 < c) : printed a b c d = term a (b * Real.sqrt c) c d := by
  have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  funext n
  unfold printed term
  congr 2
  funext y
  congr 2
  field_simp

theorem borel_hasSum {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : d < 0) (x : ℝ)
    (hx : |b * x / a| < 1) :
    HasSum (fun n => term a b c d n * ((-d) * x) ^ n / n.factorial) (S_mo_440673.borel a b c d x) := by
  have hr : |-b * x / a| < 1 := by rw [neg_mul, neg_div, abs_neg]; exact hx
  have hgeo := (hasSum_geometric_of_abs_lt_one hr).mul_left (1 / a)
  have hgeo' : Summable fun m : ℕ => ‖1 / a * (-b * x / a) ^ m‖ := by
    have := (summable_geometric_of_lt_one (abs_nonneg _) hr).mul_left (1 / |a|)
    refine this.congr (fun m => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (one_div_pos.mpr ha), abs_of_pos ha]
  have h := hasSum_even_cauchy (hasSum_exp_series (-c * x ^ 2)) hgeo
    (summable_norm_exp_series _) hgeo'
  have hpos : 0 < a + b * x := by
    have := (abs_lt.mp hx).1
    rw [lt_div_iff₀ ha] at this
    linarith
  have hd' : -d ≠ 0 := by linarith
  have key : HasSum (fun n => coef a b c n * x ^ n) (Real.exp (-c * x ^ 2) / (a + b * x)) := by
    convert h using 1
    · funext n
      unfold coef
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range] at hk
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * k + m := ⟨n - 2 * k, by omega⟩
      have e1 : 2 * k + m - 2 * k = m := by omega
      rw [e1, div_pow]
      field_simp
      ring
    · have : 1 - -b * x / a = (a + b * x) / a := by field_simp; ring
      rw [this]
      field_simp
  have := key.div_const (-d)
  unfold S_mo_440673.borel
  refine this.congr_fun (fun n => ?_)
  rw [term_eq ha hc]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_pow, pow_succ]
  field_simp

theorem borel_analytic {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) (hx : 0 ≤ x) :
    AnalyticAt ℝ (S_mo_440673.borel a b c d) x := by
  have hpos : a + b * x ≠ 0 := by positivity
  unfold S_mo_440673.borel
  apply AnalyticAt.div_const
  exact (by fun_prop : AnalyticAt ℝ (fun x => Real.exp (-c * x ^ 2)) x).div
    (by fun_prop : AnalyticAt ℝ (fun x => a + b * x) x) hpos

theorem laplace_part (a b c d : ℝ) (hd : d < 0) :
    (∫ x in Ioi (0:ℝ), (-d) * Real.exp (d * x) * borel a b c d x) = integralValue a b c d := by
  unfold integralValue S_mo_440673.borel
  congr 1
  funext x
  have hd' : -d ≠ 0 := by linarith
  have hd0 : d ≠ 0 := hd.ne
  rw [show -c * x ^ 2 + d * x = d * x + -c * x ^ 2 by ring, Real.exp_add]
  field_simp

theorem image_affine_Ioi {p q : ℝ} (hp : 0 < p) : (fun x => p * x + q) '' Ioi 0 = Ioi q := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [mem_Ioi] at hx ⊢
    nlinarith
  · intro hy
    simp only [mem_Ioi] at hy
    refine ⟨(y - q) / p, ?_, ?_⟩
    · simp only [mem_Ioi]; apply div_pos <;> linarith
    · simp only; field_simp; ring

theorem affine_cov {p q : ℝ} (hp : 0 < p) (g : ℝ → ℝ) :
    ∫ t in Ioi q, g t = ∫ x in Ioi (0:ℝ), p * g (p * x + q) := by
  rw [← image_affine_Ioi hp]
  rw [integral_image_eq_integral_abs_deriv_smul (f' := fun _ => p) measurableSet_Ioi]
  · simp [abs_of_pos hp]
  · intro x _
    have := ((hasDerivAt_id x).const_mul p).add_const q
    simp only [id, mul_one] at this
    exact this.hasDerivWithinAt
  · intro x _ y _ h
    simp only at h
    have : p * x = p * y := by linarith
    exact mul_left_cancel₀ hp.ne' this

theorem part5 (a d : ℝ) (hd : d < 0) : integralValue a 0 0 d = -1 / (a * d) := by
  unfold integralValue
  simp only [neg_zero, zero_mul, zero_add, zero_mul, add_zero]
  rw [integral_div, integral_exp_mul_Ioi hd 0]
  simp only [mul_zero, Real.exp_zero]
  rw [div_div, mul_comm d a]

theorem part3 (a c d : ℝ) (hc : 0 < c) : integralValue a 0 c d =
      Real.sqrt Real.pi / (2 * a * Real.sqrt c) * Real.exp (d ^ 2 / (4 * c)) *
        erfc (-d / (2 * Real.sqrt c)) := by
  by_cases ha : a = 0
  · subst ha; simp [integralValue]
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  unfold integralValue erfc
  simp only [zero_mul, add_zero]
  rw [integral_div, affine_cov hs (q := -d / (2 * Real.sqrt c)) (fun y => Real.exp (-y ^ 2)), integral_const_mul]
  have e : ∀ x : ℝ, Real.exp (-(Real.sqrt c * x + -d / (2 * Real.sqrt c)) ^ 2) =
      Real.exp (-c * x ^ 2 + d * x) * Real.exp (-(d ^ 2 / (4 * c))) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    have : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    field_simp
    rw [this]
    ring
  simp_rw [e]
  rw [integral_mul_const]
  have h2 : Real.exp (d ^ 2 / (4 * c)) * Real.exp (-(d ^ 2 / (4 * c))) = 1 := by
    rw [← Real.exp_add]; simp
  set I := ∫ x in Ioi (0:ℝ), Real.exp (-c * x ^ 2 + d * x)
  set E1 := Real.exp (d ^ 2 / (4 * c))
  set E2 := Real.exp (-(d ^ 2 / (4 * c)))
  have hpi' : Real.sqrt Real.pi ≠ 0 := hpi.ne'
  have hs' : Real.sqrt c ≠ 0 := hs.ne'
  field_simp
  linear_combination (-I) * h2


theorem part4 (a b d : ℝ) (hab : 0 < a / b) (hd : d < 0) :
    integralValue a b 0 d = Real.exp (-d * (a / b)) / b * upperHalf 0 (-d * (a / b)) := by
  have hb : b ≠ 0 := by rintro rfl; simp at hab
  have hpd : 0 < -d := by linarith
  have har : a = b * (a / b) := by field_simp
  unfold integralValue upperHalf
  rw [affine_cov hpd (q := -d * (a / b)) (fun t => Real.exp (-t) * Real.sqrt t ^ 0 / t),
    ← integral_const_mul]
  set r := a / b with hrdef
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [mem_Ioi] at hx
  have hxr : 0 < x + r := by linarith
  have e1 : a + b * x = b * (x + r) := by linear_combination har
  have e2 : -d * x + -d * r = -d * (x + r) := by ring
  have e3 : Real.exp (-(-d * (x + r))) = Real.exp (d * x) * Real.exp (d * r) := by
    rw [← Real.exp_add]; ring_nf
  have e4 : Real.exp (-d * r) * Real.exp (d * r) = 1 := by
    rw [← Real.exp_add]; simp
  rw [e1, e2, e3, pow_zero, mul_one]
  simp only [neg_zero, zero_mul, zero_add]
  set E1 := Real.exp (-d * r)
  set E2 := Real.exp (d * r)
  have hxr' : x + r ≠ 0 := hxr.ne'
  have hd' : -d ≠ 0 := hpd.ne'
  have : E1 / b * (-d * (Real.exp (d * x) * E2 / (-d * (x + r)))) =
      Real.exp (d * x) * (E1 * E2) / (b * (x + r)) := by
    have hd0 : d ≠ 0 := hd.ne
    field_simp
  rw [this, e4, mul_one]


noncomputable def FF (z : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * Real.sqrt t ^ n / t * (z ^ n / n.factorial)

noncomputable def gB (z q : ℝ) (t : ℝ) : ℝ := Real.exp (2 * z ^ 2) / q * Real.exp (-(1 / 2) * t)

theorem dom_bound {q t w : ℝ} (hq : 0 < q) (ht : q < t) (hw : 0 ≤ w) (n : ℕ) :
    Real.exp (-t) * Real.sqrt t ^ n / t * (w ^ n / n.factorial) ≤ (1 / 2) ^ n * gB w q t := by
  have ht0 : 0 < t := lt_trans hq ht
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have h1 : (2 * w * Real.sqrt t) ^ n / n.factorial ≤ Real.exp (2 * w * Real.sqrt t) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have h2 : 2 * w * Real.sqrt t ≤ t / 2 + 2 * w ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt t - 2 * w), Real.sq_sqrt ht0.le]
  have hPQ : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  unfold gB
  calc Real.exp (-t) * Real.sqrt t ^ n / t * (w ^ n / n.factorial)
      = (1 / 2) ^ n * ((2 * w * Real.sqrt t) ^ n / n.factorial) * (Real.exp (-t) / t) := by
        rw [mul_pow, mul_pow]
        rw [show (1 / 2 : ℝ) ^ n * (2 ^ n * w ^ n * Real.sqrt t ^ n / n.factorial) * (Real.exp (-t) / t)
          = ((1 / 2) ^ n * 2 ^ n) * (Real.exp (-t) * Real.sqrt t ^ n / t * (w ^ n / n.factorial)) by ring,
          hPQ, one_mul]
    _ ≤ (1 / 2) ^ n * Real.exp (2 * w * Real.sqrt t) * (Real.exp (-t) / t) := by
        gcongr
    _ ≤ (1 / 2) ^ n * Real.exp (t / 2 + 2 * w ^ 2) * (Real.exp (-t) / q) := by
        gcongr
    _ = (1 / 2) ^ n * (Real.exp (2 * w ^ 2) / q * Real.exp (-(1 / 2) * t)) := by
        have : Real.exp (t / 2 + 2 * w ^ 2) * Real.exp (-t) = Real.exp (2 * w ^ 2) * Real.exp (-(1 / 2) * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [show (1 / 2 : ℝ) ^ n * Real.exp (t / 2 + 2 * w ^ 2) * (Real.exp (-t) / q) =
          (1 / 2) ^ n * (Real.exp (t / 2 + 2 * w ^ 2) * Real.exp (-t)) / q by ring, this]
        ring

theorem gB_integrable (z : ℝ) {q : ℝ} : IntegrableOn (gB z q) (Ioi q) := by
  unfold gB
  exact (exp_neg_integrableOn_Ioi q (by norm_num : (0:ℝ) < 1 / 2)).const_mul _

theorem FF_measurable (z : ℝ) (n : ℕ) : Measurable (FF z n) := by
  unfold FF
  fun_prop

theorem norm_FF {z t : ℝ} (ht : 0 < t) (n : ℕ) :
    ‖FF z n t‖ = Real.exp (-t) * Real.sqrt t ^ n / t * (|z| ^ n / n.factorial) := by
  unfold FF
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_div, abs_pow,
    abs_of_pos (by positivity : (0:ℝ) < n.factorial)]

theorem FF_integrable {q : ℝ} (hq : 0 < q) (z : ℝ) (n : ℕ) : IntegrableOn (FF z n) (Ioi q) := by
  refine Integrable.mono' ((gB_integrable |z|).const_mul ((1 / 2) ^ n))
    (FF_measurable z n).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  simp only [mem_Ioi] at ht
  rw [norm_FF (lt_trans hq ht)]
  exact dom_bound hq ht (abs_nonneg z) n

theorem int_norm_FF_le {q : ℝ} (hq : 0 < q) (z : ℝ) (n : ℕ) :
    ∫ t in Ioi q, ‖FF z n t‖ ≤ (1 / 2) ^ n * ∫ t in Ioi q, gB |z| q t := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
    ((gB_integrable |z|).const_mul _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  simp only [mem_Ioi] at ht
  show ‖FF z n t‖ ≤ (1 / 2) ^ n * gB |z| q t
  rw [norm_FF (lt_trans hq ht)]
  exact dom_bound hq ht (abs_nonneg z) n

theorem upper_eq (q z : ℝ) (n : ℕ) : upperHalf n q * z ^ n / n.factorial = ∫ t in Ioi q, FF z n t := by
  unfold upperHalf FF
  rw [integral_mul_const, mul_div_assoc]

theorem summable_int_norm {q : ℝ} (hq : 0 < q) (z : ℝ) :
    Summable fun n => ∫ t in Ioi q, ‖FF z n t‖ := by
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _)
    (int_norm_FF_le hq z) (summable_geometric_two.mul_right _)

theorem part1 (q z : ℝ) (hq : 0 < q) :
    Summable fun n : ℕ => |upperHalf n q * z ^ n / n.factorial| := by
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) (summable_int_norm hq z)
  rw [upper_eq, ← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem psi_integral {q : ℝ} (hq : 0 < q) (z : ℝ) :
    psi q z = ∫ t in Ioi q, Real.exp (-t) / t * Real.exp (z * Real.sqrt t) := by
  unfold psi
  simp_rw [upper_eq]
  rw [integral_tsum_of_summable_integral_norm (FF_integrable hq z) (summable_int_norm hq z)]
  congr 1
  funext t
  have e : ∀ n, FF z n t = Real.exp (-t) / t * ((z * Real.sqrt t) ^ n / n.factorial) := by
    intro n; unfold FF; rw [mul_pow]; ring
  simp_rw [e]
  rw [tsum_mul_left, (hasSum_exp_series _).tsum_eq]


theorem image_quad_Ioi {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    (fun x => c * (x + r) ^ 2) '' Ioi 0 = Ioi (c * r ^ 2) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [mem_Ioi] at hx ⊢
    have : r ^ 2 < (x + r) ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left this hc
  · intro hy
    simp only [mem_Ioi] at hy
    have hyc : r ^ 2 < y / c := by rw [lt_div_iff₀ hc]; linarith
    have hs : r < Real.sqrt (y / c) := by
      rw [show r = Real.sqrt (r ^ 2) by rw [Real.sqrt_sq hr.le]]
      exact Real.sqrt_lt_sqrt (by positivity) hyc
    refine ⟨Real.sqrt (y / c) - r, ?_, ?_⟩
    · simp only [mem_Ioi]; linarith
    · simp only [sub_add_cancel]
      have hy0 : 0 ≤ y / c := by have := sq_nonneg r; linarith
      rw [Real.sq_sqrt hy0]
      field_simp

theorem quad_cov {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (g : ℝ → ℝ) :
    ∫ t in Ioi (c * r ^ 2), g t = ∫ x in Ioi (0:ℝ), |2 * c * (x + r)| * g (c * (x + r) ^ 2) := by
  rw [← image_quad_Ioi hc hr]
  rw [integral_image_eq_integral_abs_deriv_smul (f' := fun x => 2 * c * (x + r)) measurableSet_Ioi]
  · simp only [smul_eq_mul]
  · intro x _
    have h1 : HasDerivAt (fun y => y + r) 1 x := (hasDerivAt_id' x).add_const r
    have h2 := (h1.fun_pow 2).const_mul c
    exact (h2.congr_deriv (by norm_num; ring)).hasDerivWithinAt
  · intro x hx y hy h
    simp only [mem_Ioi] at hx hy h
    have h2 : (x + r) ^ 2 = (y + r) ^ 2 := mul_left_cancel₀ hc.ne' h
    have := (pow_left_inj₀ (by linarith : (0:ℝ) ≤ x + r) (by linarith : (0:ℝ) ≤ y + r)
      (by norm_num : (2:ℕ) ≠ 0)).mp h2
    linarith

theorem exp_quad_integrable {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-c * x ^ 2 + d * x)) := by
  have h := ((integrable_exp_neg_mul_sq hc).comp_sub_right (d / (2 * c))).const_mul
    (Real.exp (d ^ 2 / (4 * c)))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

theorem part2 (a b c d : ℝ) (hab : 0 < a / b) (hc : 0 < c) :
    IntegrableOn (fun x => Real.exp (-c * x ^ 2 + d * x) / (a + b * x)) (Ioi 0) ∧
      integralValue a b c d = Real.exp (-c * (a / b) ^ 2 - d * (a / b)) / (2 * b) *
        psi (c * (a / b) ^ 2) ((2 * c * (a / b) + d) / Real.sqrt c) := by
  have hb : b ≠ 0 := by rintro rfl; simp at hab
  have har : a = b * (a / b) := by field_simp
  have hsign := div_pos_iff.mp hab
  have habs : ∀ x : ℝ, 0 < x → |a| ≤ |a + b * x| := by
    intro x hx
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos (by positivity)]; nlinarith
    · rw [abs_of_neg h1, abs_of_neg (by nlinarith)]; nlinarith
  have ha0 : 0 < |a| := by
    rcases hsign with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact abs_pos.mpr h1.ne'
    · exact abs_pos.mpr h1.ne
  constructor
  · refine Integrable.mono' ((exp_quad_integrable hc d).integrableOn.div_const |a|)
      (by fun_prop : Measurable fun x : ℝ => Real.exp (-c * x ^ 2 + d * x) / (a + b * x)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    simp only [mem_Ioi] at hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le ha0 (habs x hx)
  · set r := a / b with hrdef
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hq : 0 < c * r ^ 2 := by positivity
    rw [psi_integral hq, quad_cov hc hab, ← integral_const_mul]
    unfold integralValue
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [mem_Ioi] at hx
    have hxr : 0 < x + r := by linarith
    have e1 : a + b * x = b * (x + r) := by linear_combination har
    have esq : Real.sqrt (c * (x + r) ^ 2) = Real.sqrt c * (x + r) := by
      rw [Real.sqrt_mul hc.le, Real.sqrt_sq hxr.le]
    have ez : (2 * c * r + d) / Real.sqrt c * (Real.sqrt c * (x + r)) = (2 * c * r + d) * (x + r) := by
      field_simp
    have key : Real.exp (-c * r ^ 2 - d * r) * (Real.exp (-(c * (x + r) ^ 2)) *
        Real.exp ((2 * c * r + d) * (x + r))) = Real.exp (-c * x ^ 2 + d * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [esq, ez, abs_of_pos (by positivity), e1, ← key]
    have hxr' : x + r ≠ 0 := hxr.ne'
    have hc' : c ≠ 0 := hc.ne'
    field_simp

end OMA.X271w3A

open OMA.X271w3A in
theorem OMA.solution : type_of% @OMA.S_mo_440673.main := by
  refine ⟨fun q z hq => part1 q z hq, fun a b c d hab hc => part2 a b c d hab hc,
    fun a c d hc => part3 a c d hc, fun a b d hab hd => part4 a b d hab hd,
    fun a d hd => part5 a d hd, ?_⟩
  intro a b c d ha hb hc hd
  refine ⟨fun x y => part6a hc x y, tendsto_part ha hb hc hd, not_summable_term ha hb hc hd,
    printed_eq hc, ?_, fun x hx => borel_hasSum ha hc hd x hx,
    fun x hx => borel_analytic ha hb x hx, laplace_part a b c d hd⟩
  rw [printed_eq hc]
  exact not_summable_term ha (mul_pos hb (Real.sqrt_pos.mpr hc)) hc hd
