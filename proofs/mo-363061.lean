import OMAStatements.S_mo_363061
import Mathlib

namespace W212

noncomputable def c (k : ℕ) : ℝ := Real.exp (-(4:ℝ)^k) / 4^(k+1)
noncomputable def g (k : ℕ) (x : ℝ) : ℝ := c k * ((⌊(2:ℝ)^k * x⌋ : ℤ) : ℝ)
noncomputable def f (x : ℝ) : ℝ := ∑' k, g k x

theorem c_pos (k : ℕ) : 0 < c k := by unfold c; positivity

theorem c_two (k : ℕ) : c k * 2^(k+1) = Real.exp (-(4:ℝ)^k) / 2 / 2^k := by
  unfold c
  have : (4:ℝ)^(k+1) = 2^(k+1) * 2^(k+1) := by
    rw [← mul_pow]; norm_num
  rw [this, pow_succ]
  field_simp

theorem exp_le_one' (k : ℕ) : Real.exp (-(4:ℝ)^k) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have : (0:ℝ) ≤ 4^k := by positivity
  linarith

theorem floor_diff (a b : ℝ) : |((⌊a⌋ : ℤ) : ℝ) - ((⌊b⌋ : ℤ) : ℝ)| ≤ |a - b| + 1 := by
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le b
  have h4 := Int.lt_floor_add_one b
  rw [abs_le]
  have := abs_le.mp (le_refl |a - b|)
  constructor <;> linarith [this.1, this.2]

theorem g_abs (k : ℕ) (x : ℝ) : |g k x| ≤ (|x| + 1) * 2 / 2 / 2^k := by
  unfold g
  rw [abs_mul, abs_of_pos (c_pos k)]
  have h := floor_diff ((2:ℝ)^k * x) 0
  simp only [Int.floor_zero, Int.cast_zero, sub_zero] at h
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^k)] at h
  have h2 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hx : 0 ≤ |x| := abs_nonneg x
  have h3 : |((⌊(2:ℝ)^k * x⌋ : ℤ) : ℝ)| ≤ 2^(k+1) * (|x| + 1) := by
    rw [pow_succ]; nlinarith
  calc c k * |((⌊(2:ℝ)^k * x⌋ : ℤ) : ℝ)| ≤ c k * (2^(k+1) * (|x| + 1)) :=
        mul_le_mul_of_nonneg_left h3 (c_pos k).le
    _ = (c k * 2^(k+1)) * (|x| + 1) := by ring
    _ = Real.exp (-(4:ℝ)^k) / 2 / 2^k * (|x| + 1) := by rw [c_two]
    _ ≤ 1 / 2 / 2^k * (|x| + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right (exp_le_one' k) (by norm_num)
    _ ≤ (|x| + 1) * 2 / 2 / 2^k := by
        have h0 : (0:ℝ) < 2^k := by positivity
        have e1 : 1 / 2 / 2^k * (|x| + 1) = (|x| + 1) / 2 / 2^k := by ring
        rw [e1]
        apply div_le_div_of_nonneg_right _ h0.le
        linarith

theorem g_summable (x : ℝ) : Summable (fun k => g k x) := by
  apply Summable.of_norm_bounded (g := fun k : ℕ => (|x| + 1) * 2 / 2 / 2^k)
    (summable_geometric_two' _)
  intro k
  rw [Real.norm_eq_abs]
  exact g_abs k x

theorem g_mono (k : ℕ) {x y : ℝ} (h : x ≤ y) : g k x ≤ g k y := by
  unfold g
  apply mul_le_mul_of_nonneg_left _ (c_pos k).le
  exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem f_strictMono : StrictMono f := by
  intro x y hxy
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (y - x))
  have hk2 : (k:ℝ) < 2^k := by exact_mod_cast Nat.lt_two_pow_self
  have hpos : 0 < y - x := sub_pos.mpr hxy
  have h1 : 1 < (2:ℝ)^k * (y - x) := by
    have := (div_lt_iff₀ hpos).mp (lt_trans hk hk2)
    linarith
  apply Summable.tsum_lt_tsum (i := k) (fun j => g_mono j hxy.le) _ (g_summable x) (g_summable y)
  unfold g
  apply mul_lt_mul_of_pos_left _ (c_pos k)
  have : ⌊(2:ℝ)^k * x⌋ + 1 ≤ ⌊(2:ℝ)^k * y⌋ := by
    rw [Int.le_floor]
    push_cast
    have := Int.floor_le ((2:ℝ)^k * x)
    nlinarith
  have h2 : ⌊(2:ℝ)^k * x⌋ < ⌊(2:ℝ)^k * y⌋ := by omega
  exact_mod_cast h2

theorem floor_le_of (x y : ℝ) (k n : ℕ) (h : k ≤ n) (hf : ⌊(2:ℝ)^n * x⌋ = ⌊(2:ℝ)^n * y⌋) :
    ⌊(2:ℝ)^k * x⌋ ≤ ⌊(2:ℝ)^k * y⌋ := by
  rw [Int.le_floor]
  have h1 := Int.floor_le ((2:ℝ)^k * x)
  have hp : (0:ℝ) < 2^(n-k) := by positivity
  have e : ∀ t : ℝ, (2:ℝ)^n * t = 2^k * t * 2^(n-k) := by
    intro t
    have : (2:ℝ)^n = 2^k * 2^(n-k) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have h2 : (⌊(2:ℝ)^k * x⌋ * 2^(n-k) : ℤ) ≤ ⌊(2:ℝ)^n * x⌋ := by
    rw [Int.le_floor]
    push_cast
    rw [e x]
    exact mul_le_mul_of_nonneg_right h1 hp.le
  rw [hf, Int.le_floor] at h2
  push_cast at h2
  rw [e y] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem f_close (x y : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) (hy : y ∈ Set.Ico (0:ℝ) 1) (n : ℕ)
    (hf : ⌊(2:ℝ)^n * x⌋ = ⌊(2:ℝ)^n * y⌋) : |f x - f y| ≤ Real.exp (-(4:ℝ)^n) := by
  have hterm : ∀ k : ℕ, ‖g k x - g k y‖ ≤ Real.exp (-(4:ℝ)^n) / 2 / 2^k := by
    intro k
    rw [Real.norm_eq_abs]
    by_cases hk : k ≤ n
    · have : ⌊(2:ℝ)^k * x⌋ = ⌊(2:ℝ)^k * y⌋ :=
        le_antisymm (floor_le_of x y k n hk hf) (floor_le_of y x k n hk hf.symm)
      unfold g
      rw [this, sub_self, abs_zero]
      positivity
    · rw [not_le] at hk
      unfold g
      rw [← mul_sub, abs_mul, abs_of_pos (c_pos k)]
      have h := floor_diff ((2:ℝ)^k * x) ((2:ℝ)^k * y)
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^k)] at h
      have hxy : |x - y| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have h2 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      have h3 : |((⌊(2:ℝ)^k * x⌋ : ℤ) : ℝ) - ((⌊(2:ℝ)^k * y⌋ : ℤ) : ℝ)| ≤ 2^(k+1) := by
        rw [pow_succ]; nlinarith
      calc c k * |((⌊(2:ℝ)^k * x⌋ : ℤ) : ℝ) - ((⌊(2:ℝ)^k * y⌋ : ℤ) : ℝ)|
          ≤ c k * 2^(k+1) := mul_le_mul_of_nonneg_left h3 (c_pos k).le
        _ = Real.exp (-(4:ℝ)^k) / 2 / 2^k := c_two k
        _ ≤ Real.exp (-(4:ℝ)^n) / 2 / 2^k := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ (by norm_num)
          apply Real.exp_le_exp.mpr
          have : (4:ℝ)^n ≤ 4^k := pow_le_pow_right₀ (by norm_num) hk.le
          linarith
  have hs : Summable (fun k => g k x - g k y) := (g_summable x).sub (g_summable y)
  have hsn : Summable (fun k => ‖g k x - g k y‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hterm (summable_geometric_two' _)
  have e : f x - f y = ∑' k, (g k x - g k y) := by
    unfold f
    rw [(g_summable x).tsum_sub (g_summable y)]
  rw [e, ← Real.norm_eq_abs]
  calc ‖∑' k, (g k x - g k y)‖ ≤ ∑' k, ‖g k x - g k y‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' k : ℕ, Real.exp (-(4:ℝ)^n) / 2 / 2^k :=
        hsn.tsum_le_tsum hterm (summable_geometric_two' _)
    _ = Real.exp (-(4:ℝ)^n) := tsum_geometric_two' _

end W212

open MeasureTheory in
theorem W212.core (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    ∫⁻ y, ENNReal.ofReal (-Real.log ‖((W212.f x : ℝ) : ℂ) - ((W212.f y : ℝ) : ℂ)‖)
      ∂(volume.restrict (Set.Ico (0:ℝ) 1)) = ⊤ := by
  have hfm : Measurable W212.f := W212.f_strictMono.monotone.measurable
  have hG : Measurable (fun y : ℝ =>
      ENNReal.ofReal (-Real.log ‖((W212.f x : ℝ) : ℂ) - ((W212.f y : ℝ) : ℂ)‖)) := by
    have : Measurable (fun y : ℝ => ((W212.f y : ℝ) : ℂ)) := Complex.measurable_ofReal.comp hfm
    fun_prop
  have hI : ∀ n : ℕ, (n : ENNReal) ≤
      ∫⁻ y, ENNReal.ofReal (-Real.log ‖((W212.f x : ℝ) : ℂ) - ((W212.f y : ℝ) : ℂ)‖)
        ∂(volume.restrict (Set.Ico (0:ℝ) 1)) := by
    intro n
    have hp : (0:ℝ) < 2^n := by positivity
    have ha0 : 0 ≤ ⌊(2:ℝ)^n * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hp.le hx.1)
    have ha1 : ⌊(2:ℝ)^n * x⌋ + 1 ≤ 2^n := by
      have : ⌊(2:ℝ)^n * x⌋ < 2^n := by
        rw [Int.floor_lt]; push_cast; nlinarith [hx.2]
      omega
    have ha0' : (0:ℝ) ≤ ((⌊(2:ℝ)^n * x⌋ : ℤ) : ℝ) := by exact_mod_cast ha0
    have ha1' : ((⌊(2:ℝ)^n * x⌋ : ℤ) : ℝ) + 1 ≤ 2^n := by exact_mod_cast ha1
    have hJsub : Set.Ico (((⌊(2:ℝ)^n * x⌋ : ℤ) : ℝ) / 2^n) ((((⌊(2:ℝ)^n * x⌋ : ℤ) : ℝ) + 1) / 2^n)
        ⊆ Set.Ico (0:ℝ) 1 := by
      intro y hy
      refine ⟨le_trans (by positivity) hy.1, lt_of_lt_of_le hy.2 ?_⟩
      rw [div_le_one hp]; exact ha1'
    have hJ : ∀ y ∈ Set.Ico (((⌊(2:ℝ)^n * x⌋ : ℤ) : ℝ) / 2^n)
        ((((⌊(2:ℝ)^n * x⌋ : ℤ) : ℝ) + 1) / 2^n) \ {x},
        ENNReal.ofReal ((4:ℝ)^n) ≤
          ENNReal.ofReal (-Real.log ‖((W212.f x : ℝ) : ℂ) - ((W212.f y : ℝ) : ℂ)‖) := by
      intro y hy
      have hyI := hJsub hy.1
      have hfl : ⌊(2:ℝ)^n * x⌋ = ⌊(2:ℝ)^n * y⌋ := by
        symm
        rw [Int.floor_eq_iff]
        have h1 := hy.1.1
        have h2 := hy.1.2
        rw [div_le_iff₀ hp] at h1
        rw [lt_div_iff₀ hp] at h2
        constructor <;> linarith
      have hc := W212.f_close x y hx hyI n hfl
      have hne : W212.f x - W212.f y ≠ 0 := by
        intro h
        exact hy.2 (W212.f_strictMono.injective (sub_eq_zero.mp h)).symm
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      apply ENNReal.ofReal_le_ofReal
      have := (Real.log_le_iff_le_exp (abs_pos.mpr hne)).mpr hc
      linarith
    have hmark := mul_meas_ge_le_lintegral (μ := volume.restrict (Set.Ico (0:ℝ) 1)) hG
      (ENNReal.ofReal ((4:ℝ)^n))
    have hmeas : ENNReal.ofReal (1 / 2^n) ≤ (volume.restrict (Set.Ico (0:ℝ) 1))
        {y | ENNReal.ofReal ((4:ℝ)^n) ≤
          ENNReal.ofReal (-Real.log ‖((W212.f x : ℝ) : ℂ) - ((W212.f y : ℝ) : ℂ)‖)} := by
      refine le_trans ?_ (measure_mono hJ)
      rw [Measure.restrict_eq_self _ (Set.sdiff_subset.trans hJsub),
        measure_sdiff_null (measure_singleton x), Real.volume_Ico]
      apply ENNReal.ofReal_le_ofReal
      apply le_of_eq
      field_simp
      ring
    refine le_trans ?_ hmark
    refine le_trans (b := ENNReal.ofReal ((4:ℝ)^n) * ENNReal.ofReal (1 / 2^n)) ?_ (by gcongr)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have h4 : (4:ℝ)^n = 2^n * 2^n := by rw [← mul_pow]; norm_num
    rw [h4]
    have hk2 : (n:ℝ) < 2^n := by exact_mod_cast Nat.lt_two_pow_self
    have : (2:ℝ)^n * 2^n * (1 / 2^n) = 2^n := by field_simp
    rw [this]
    exact hk2.le
  by_contra h
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h
  exact absurd (hI n) (not_le.mpr hn)

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_363061.main := by
  have hfm : Measurable W212.f := W212.f_strictMono.monotone.measurable
  have hFm : Measurable (fun y : ℝ => ((W212.f y : ℝ) : ℂ)) := Complex.measurable_ofReal.comp hfm
  have hFinj : Function.Injective (fun y : ℝ => ((W212.f y : ℝ) : ℂ)) := fun a b hab =>
    W212.f_strictMono.injective (Complex.ofReal_injective hab)
  have hK : IsCompact ((fun r : ℝ => (r : ℂ)) '' Set.Icc (W212.f 0) (W212.f 1)) :=
    isCompact_Icc.image Complex.continuous_ofReal
  refine ⟨(volume.restrict (Set.Ico (0:ℝ) 1)).map (fun y : ℝ => ((W212.f y : ℝ) : ℂ)), ?_,
    ⟨_, hK, ?_⟩, ?_, ?_⟩
  · exact Measure.isFiniteMeasure_map _ _
  · rw [Measure.map_apply hFm hK.measurableSet.compl, Measure.restrict_apply (hFm hK.measurableSet.compl)]
    convert measure_empty (μ := volume)
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro h1 h2
    exact h1 ⟨W212.f y, ⟨W212.f_strictMono.monotone h2.1, W212.f_strictMono.monotone h2.2.le⟩, rfl⟩
  · intro z
    rw [Measure.map_apply hFm (measurableSet_singleton z)]
    refine le_antisymm (le_trans (Measure.restrict_le_self _) (le_of_eq ?_)) (by positivity)
    apply Set.Subsingleton.measure_zero
    intro a ha b hb
    exact hFinj (ha.trans hb.symm)
  · refine lt_of_lt_of_le ?_ (Measure.le_map_apply hFm.aemeasurable _)
    refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ico (0:ℝ) 1) ?_)
    · rw [Measure.restrict_apply_self, Real.volume_Ico]; simp
    · intro x hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [lintegral_map _ hFm]
      · exact W212.core x hx
      · fun_prop
