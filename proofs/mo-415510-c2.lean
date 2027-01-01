import OMAStatements.S_mo_415510_c2
import Mathlib

namespace W4e415510
open OMA.S_mo_415510_c2 Set Real MeasureTheory

lemma rad_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (t : ℝ) : 0 < 1 - x ^ 2 * sin t ^ 2 := by
  have h2 : x ^ 2 < 1 := by nlinarith
  have h3 := sin_sq_le_one t
  nlinarith [mul_le_of_le_one_right (sq_nonneg x) h3]

lemma ker_cont {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Continuous fun t => 1 / sqrt (1 - x ^ 2 * sin t ^ 2) :=
  continuous_const.div (by fun_prop) fun t => (sqrt_pos.2 (rad_pos h0 h1 t)).ne'

lemma K_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 < K x :=
  intervalIntegral.intervalIntegral_pos_of_pos ((ker_cont h0 h1).intervalIntegrable _ _)
    (fun t => one_div_pos.2 (sqrt_pos.2 (rad_pos h0 h1 t))) (by positivity)

lemma K_lt {x y : ℝ} (h0 : 0 ≤ x) (hxy : x < y) (h1 : y < 1) : K x < K y := by
  have hsq : x ^ 2 < y ^ 2 := by nlinarith
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
    (ker_cont h0 (hxy.trans h1)).continuousOn (ker_cont (h0.trans hxy.le) h1).continuousOn
    (fun t _ => ?_) ⟨π / 2, ⟨by positivity, le_rfl⟩, ?_⟩
  · refine one_div_le_one_div_of_le (sqrt_pos.2 (rad_pos (h0.trans hxy.le) h1 t)) (sqrt_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_right hsq.le (sq_nonneg (sin t))]
  · refine one_div_lt_one_div_of_lt (sqrt_pos.2 (rad_pos (h0.trans hxy.le) h1 _))
      (sqrt_lt_sqrt (rad_pos (h0.trans hxy.le) h1 _).le ?_)
    rw [sin_pi_div_two]; linarith

lemma compl_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : comod x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  have h2 : x ^ 2 < 1 := by nlinarith
  have h3 : 0 < x ^ 2 := by positivity
  exact ⟨sqrt_pos.2 (by linarith), (sqrt_lt' one_pos).2 (by linarith)⟩

lemma compl_compl' {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : comod (comod x) = x := by
  obtain ⟨h0, h1⟩ := hx
  have h2 : x ^ 2 < 1 := by nlinarith
  unfold comod
  rw [sq_sqrt (by linarith), sub_sub_cancel, sqrt_sq h0.le]

lemma ratio_eq (x : ℝ) : ratio x = (K (comod x) / K x) ^ 2 := by
  rw [div_pow]; rfl

lemma ratio_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < ratio x := by
  rw [ratio_eq]
  have h := compl_mem hx
  have := K_pos hx.1.le hx.2
  have := K_pos h.1.le h.2
  positivity

lemma anti : StrictAntiOn ratio (Ioo 0 1) := by
  intro x hx y hy hxy
  have cx := compl_mem hx
  have cy := compl_mem hy
  have hc : comod y < comod x := by
    refine sqrt_lt_sqrt ?_ ?_ <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have a := K_lt hx.1.le hxy hy.2
  have b := K_lt cy.1.le hc cx.2
  have p1 := K_pos hx.1.le hx.2
  have p2 := K_pos cy.1.le cy.2
  rw [ratio_eq, ratio_eq]
  refine pow_lt_pow_left₀ ?_ (div_pos p2 (K_pos hy.1.le hy.2)).le two_ne_zero
  exact div_lt_div₀ b a.le (p2.trans b).le p1

lemma ratio_compl {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ratio (comod x) = 1 / ratio x := by
  rw [ratio_eq, ratio_eq, compl_compl' hx, one_div, ← inv_pow, inv_div]

lemma landen_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : landen x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  have hs := sqrt_pos.2 h0
  have hq := sq_sqrt h0.le
  have hs1 : sqrt x < 1 := (sqrt_lt' one_pos).2 (by linarith)
  refine ⟨by unfold landen; positivity, ?_⟩
  unfold landen
  rw [div_lt_one (by linarith)]
  nlinarith [mul_pos (sub_pos.2 hs1) (sub_pos.2 hs1)]

lemma landen_sq {x : ℝ} (h0 : 0 < x) : landen x ^ 2 = 4 * x / (1 + x) ^ 2 := by
  unfold landen
  rw [div_pow, mul_pow, sq_sqrt h0.le]; norm_num

/-- Landen's identity, by Gauss's substitution sin φ = (1+k) sin θ / (1 + k sin² θ). -/
lemma landen_K {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) : K (landen k) = (1 + k) * K k := by
  obtain ⟨h0, h1⟩ := hk
  have hl := landen_mem ⟨h0, h1⟩
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  let S : ℝ → ℝ := fun t => (1 + k) * sin t / (1 + k * sin t ^ 2)
  let φ : ℝ → ℝ := fun t => arcsin (S t)
  let φ' : ℝ → ℝ := fun t => (1 + k) * (1 - k * sin t ^ 2) / ((1 + k * sin t ^ 2) * sqrt (1 - k ^ 2 * sin t ^ 2))
  let g : ℝ → ℝ := fun t => 1 / sqrt (1 - landen k ^ 2 * sin t ^ 2)
  have hden : ∀ t, 0 < 1 + k * sin t ^ 2 := fun t => by positivity
  have hrad := fun t => rad_pos h0.le h1 t
  have hnum : ∀ t, 0 < 1 - k * sin t ^ 2 := fun t => by
    nlinarith [mul_le_of_le_one_right h0.le (sin_sq_le_one t)]
  have hSc : Continuous S := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => (hden t).ne'
  have hφc : Continuous φ := continuous_arcsin.comp hSc
  have hφ'c : Continuous φ' := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
    exact mul_ne_zero (hden t).ne' (sqrt_pos.2 (hrad t)).ne'
  have hgc : Continuous g := ker_cont hl.1.le hl.2
  have hS1 : ∀ t, 1 - S t ^ 2 = cos t ^ 2 * (1 - k ^ 2 * sin t ^ 2) / (1 + k * sin t ^ 2) ^ 2 := by
    intro t
    have := (hden t).ne'
    simp only [S]
    rw [cos_sq', div_pow, eq_div_iff (pow_ne_zero 2 this), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 this)]
    ring
  have hSb : ∀ t, S t ^ 2 ≤ 1 := by
    intro t
    have := hS1 t
    have h2 : 0 ≤ cos t ^ 2 * (1 - k ^ 2 * sin t ^ 2) / (1 + k * sin t ^ 2) ^ 2 := by
      have := (hrad t).le; positivity
    linarith
  have hder : ∀ t ∈ Ioo (min 0 (π / 2)) (max 0 (π / 2)), HasDerivWithinAt φ (φ' t) (Ioi t) t := by
    intro t ht
    rw [min_eq_left hpi, max_eq_right hpi] at ht
    have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
    have hlt : S t ^ 2 < 1 := by
      have := hS1 t
      have h2 : 0 < cos t ^ 2 * (1 - k ^ 2 * sin t ^ 2) / (1 + k * sin t ^ 2) ^ 2 := by
        have := hrad t; have := hden t; positivity
      linarith
    have hab := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hlt)
    have hS : HasDerivAt S (((1 + k) * cos t * (1 + k * sin t ^ 2) -
        (1 + k) * sin t * (k * (2 * sin t * cos t))) / (1 + k * sin t ^ 2) ^ 2) t := by
      have a := (hasDerivAt_sin t).const_mul (1 + k)
      have b := (((hasDerivAt_sin t).pow 2).const_mul k).const_add 1
      have := a.div b (hden t).ne'
      refine HasDerivAt.congr_deriv (f := S) this ?_
      simp
    have := (hasDerivAt_arcsin hab.1.ne' hab.2.ne).comp t hS
    refine (HasDerivAt.congr_deriv (f := φ) this ?_).hasDerivWithinAt
    have e : sqrt (1 - S t ^ 2) = cos t * sqrt (1 - k ^ 2 * sin t ^ 2) / (1 + k * sin t ^ 2) := by
      rw [hS1, sqrt_div' _ (by positivity), sqrt_sq (hden t).le, sqrt_mul (sq_nonneg _), sqrt_sq hc.le]
    have n1 := (hden t).ne'
    have n2 := (sqrt_pos.2 (hrad t)).ne'
    simp only [φ']
    rw [e]
    field_simp
    ring
  have hval : ∀ t, (g ∘ φ) t * φ' t = (1 + k) * (1 / sqrt (1 - k ^ 2 * sin t ^ 2)) := by
    intro t
    have hb := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (hSb t))
    have hs : sin (φ t) = S t := sin_arcsin hb.1 hb.2
    have n1 := (hden t).ne'
    have n2 := (sqrt_pos.2 (hrad t)).ne'
    have n3 := (hnum t).ne'
    have n4 : (1 + k) ≠ 0 := by positivity
    have e : 1 - landen k ^ 2 * S t ^ 2 = ((1 - k * sin t ^ 2) / (1 + k * sin t ^ 2)) ^ 2 := by
      rw [landen_sq h0]; simp only [S]; field_simp; ring
    have e2 : sqrt (1 - landen k ^ 2 * S t ^ 2) = (1 - k * sin t ^ 2) / (1 + k * sin t ^ 2) := by
      rw [e, sqrt_sq (div_nonneg (hnum t).le (hden t).le)]
    simp only [Function.comp_apply, g, φ']
    rw [hs, e2]
    field_simp
  have h := intervalIntegral.integral_comp_mul_deriv''' (a := 0) (b := π / 2) (f := φ) (f' := φ') (g := g)
    hφc.continuousOn hder hgc.continuousOn
    (hgc.continuousOn.integrableOn_compact (isCompact_uIcc.image hφc))
    (((hgc.comp hφc).mul hφ'c).continuousOn.integrableOn_compact isCompact_uIcc)
  have f0 : φ 0 = 0 := by simp [φ, S]
  have f1 : φ (π / 2) = π / 2 := by
    have : S (π / 2) = 1 := by simp only [S, sin_pi_div_two]; field_simp
    simp only [φ]; rw [this, arcsin_one]
  rw [f0, f1] at h
  simp only [hval] at h
  rw [intervalIntegral.integral_const_mul] at h
  exact h.symm

lemma ratio_landen {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ratio (landen x) = ratio x / 4 := by
  obtain ⟨h0, h1⟩ := hx
  have hl := landen_mem ⟨h0, h1⟩
  have hc := compl_mem ⟨h0, h1⟩
  have n : (1 + x) ≠ 0 := by positivity
  have e1 : comod (landen x) = (1 - x) / (1 + x) := by
    unfold comod
    rw [landen_sq h0, show 1 - 4 * x / (1 + x) ^ 2 = ((1 - x) / (1 + x)) ^ 2 by field_simp; ring,
      sqrt_sq (div_nonneg (by linarith) (by linarith))]
  have hm : (1 - x) / (1 + x) ∈ Ioo (0 : ℝ) 1 := e1 ▸ compl_mem hl
  have e2 : landen ((1 - x) / (1 + x)) = comod x := by
    have a := (landen_mem hm).1.le
    have b := hc.1.le
    rw [← sq_eq_sq₀ a b, landen_sq hm.1]
    unfold comod
    rw [sq_sqrt (by nlinarith)]
    have : 1 + (1 - x) / (1 + x) = 2 / (1 + x) := by field_simp; ring
    rw [this]; field_simp; ring
  have k1 := landen_K ⟨h0, h1⟩
  have k2 := landen_K hm
  rw [e2, show 1 + (1 - x) / (1 + x) = 2 / (1 + x) by field_simp; ring] at k2
  have p1 := (K_pos h0.le h1).ne'
  rw [ratio_eq, ratio_eq, e1, k1, k2]
  field_simp
  norm_num

lemma posrat_div {y : ℝ} : PosRat (y / 4) ↔ PosRat y := by
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨4 * q, by positivity, by push_cast; rw [h]; ring⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨q / 4, by positivity, by push_cast; rw [h]⟩

lemma posrat_inv {y : ℝ} : PosRat (1 / y) ↔ PosRat y := by
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨1 / q, by positivity, by push_cast; rw [h, one_div_one_div]⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨1 / q, by positivity, by push_cast; rw [h]⟩

lemma alg_sqrt {x : ℝ} (h0 : 0 ≤ x) (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (sqrt x) :=
  IsAlgebraic.of_pow (n := 2) two_pos (by rwa [sq_sqrt h0])

lemma alg_compl {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (comod x) :=
  alg_sqrt (by nlinarith [hx.1, hx.2]) (isAlgebraic_one.sub (h.pow 2))

lemma alg_landen {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (landen x) := by
  unfold landen
  rw [div_eq_mul_inv]
  have h2 : IsAlgebraic ℚ (2 : ℝ) := by exact_mod_cast isAlgebraic_algebraMap (R := ℚ) (A := ℝ) 2
  exact (h2.mul (alg_sqrt hx.1.le h)).mul (isAlgebraic_one.add h).inv

lemma base_mem : 1 / sqrt 2 ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  exact (lt_sqrt zero_le_one).2 (by norm_num)

lemma base_ratio : ratio (1 / sqrt 2) = 1 := by
  have : comod (1 / sqrt 2) = 1 / sqrt 2 := by
    unfold comod
    rw [div_pow, one_pow, sq_sqrt (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sqrt_div zero_le_one,
      sqrt_one]
  rw [ratio_eq, this, div_self (K_pos base_mem.1.le base_mem.2).ne', one_pow]

lemma modulus_all (n : ℕ) : modulus n ∈ Ioo (0 : ℝ) 1 ∧ IsAlgebraic ℚ (modulus n) ∧
    ratio (modulus n) = 1 / 4 ^ n := by
  induction n with
  | zero =>
    refine ⟨base_mem, ?_, by simpa [modulus] using base_ratio⟩
    change IsAlgebraic ℚ (1 / sqrt 2)
    have h2 : IsAlgebraic ℚ (2 : ℝ) := by exact_mod_cast isAlgebraic_algebraMap (R := ℚ) (A := ℝ) 2
    rw [one_div]
    exact (alg_sqrt (by norm_num) h2).inv
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    have e : modulus (n + 1) = landen (modulus n) := Function.iterate_succ_apply' _ _ _
    rw [e]
    exact ⟨landen_mem a, alg_landen a b, by rw [ratio_landen a, c, pow_succ, div_div]⟩

end W4e415510

open W4e415510 OMA.S_mo_415510_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_415510_c2.main := by
  refine ⟨anti, fun x hx => ⟨⟨ratio_compl hx, ratio_landen hx⟩, ?_, ?_, fun h =>
    ⟨alg_compl hx h, alg_landen hx h⟩⟩, fun n => ?_⟩
  · rw [ratio_compl hx]; exact posrat_inv
  · rw [ratio_landen hx]; exact posrat_div
  · obtain ⟨a, b, c⟩ := modulus_all n
    refine ⟨b, alg_compl a b, fun x hx => ⟨⟨fun h => ?_, fun h => h ▸ c⟩, ⟨fun h => ?_, fun h => ?_⟩⟩⟩
    · exact anti.injOn hx a (h.trans c.symm)
    · refine anti.injOn hx (compl_mem a) ?_
      rw [h, ratio_compl a, c, one_div_one_div]
    · rw [h, ratio_compl a, c, one_div_one_div]
