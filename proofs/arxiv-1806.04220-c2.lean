import OMAStatements.S_arxiv_1806_04220_c2
import Mathlib

namespace DP

open MeasureTheory Real OMA.S_arxiv_1806_04220_c2

/-- The hypotheses on the law of the environment. -/
structure Law (ν : Measure ℝ) (a b : ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  hab : a < b
  supp : ∀ᵐ t ∂ν, t ∈ Set.Icc a b

section OneDim

variable {ν : Measure ℝ} {a b : ℝ}

theorem Law.integrable (hL : Law ν a b) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f ν := by
  have := hL.prob
  have h1 : IntegrableOn f (Set.Icc a b) ν := hf.continuousOn.integrableOn_compact isCompact_Icc
  have h2 : ν.restrict (Set.Icc a b) = ν := Measure.restrict_eq_self_of_ae_mem hL.supp
  rw [IntegrableOn, h2] at h1
  exact h1

/-- `b - t`, with `t` clamped to `[a, b]`. -/
noncomputable def hh (a b t : ℝ) : ℝ := b - max a (min b t)

theorem hh_eq {t : ℝ} (ht : t ∈ Set.Icc a b) : hh a b t = b - t := by
  unfold hh
  rw [min_eq_right ht.2, max_eq_right ht.1]

theorem hh_nonneg (hab : a ≤ b) (t : ℝ) : 0 ≤ hh a b t := by
  unfold hh
  have : max a (min b t) ≤ b := max_le hab (min_le_left _ _)
  linarith

theorem hh_le (t : ℝ) : hh a b t ≤ b - a := by
  unfold hh
  have : a ≤ max a (min b t) := le_max_left _ _
  linarith

theorem hh_cont : Continuous (hh a b) := by
  unfold hh
  fun_prop

noncomputable def E1 (ν : Measure ℝ) (β : ℝ) : ℝ := ∫ t, exp (β * t) ∂ν
noncomputable def N1 (ν : Measure ℝ) (a b β : ℝ) : ℝ := ∫ t, hh a b t * exp (β * t) ∂ν
/-- The mean of `hh` under the tilted law. -/
noncomputable def cc (ν : Measure ℝ) (a b β : ℝ) : ℝ := N1 ν a b β / E1 ν β

theorem E1_pos (hL : Law ν a b) (β : ℝ) : 0 < E1 ν β := by
  have := hL.prob
  exact integral_exp_pos (hL.integrable (by fun_prop))

theorem N1_nonneg (hL : Law ν a b) (β : ℝ) : 0 ≤ N1 ν a b β :=
  integral_nonneg fun t => mul_nonneg (hh_nonneg hL.hab.le t) (exp_pos _).le

theorem cc_nonneg (hL : Law ν a b) (β : ℝ) : 0 ≤ cc ν a b β :=
  div_nonneg (N1_nonneg hL β) (E1_pos hL β).le

theorem cc_le (hL : Law ν a b) (β : ℝ) : cc ν a b β ≤ b - a := by
  unfold cc
  rw [div_le_iff₀ (E1_pos hL β)]
  unfold N1 E1
  rw [← integral_const_mul]
  apply integral_mono (hL.integrable (by have := hh_cont (a := a) (b := b); fun_prop))
    (hL.integrable (by fun_prop))
  intro t
  exact mul_le_mul_of_nonneg_right (hh_le t) (exp_pos _).le

/-- The tilted mean is small at low temperature. -/
theorem cc_small (hL : Law ν a b) {β η : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (hm : 0 < ν.real (Set.Ioc (b - η / 2) b)) :
    cc ν a b β ≤ η + 2 * (b - a) / (ν.real (Set.Ioc (b - η / 2) b) * η * β) := by
  have := hL.prob
  set m := ν.real (Set.Ioc (b - η / 2) b) with hmdef
  have hLpos : 0 < b - a := sub_pos.mpr hL.hab
  have hN : N1 ν a b β ≤ η * E1 ν β + (b - a) * exp (β * (b - η)) := by
    unfold N1 E1
    have e : η * ∫ t, exp (β * t) ∂ν + (b - a) * exp (β * (b - η))
        = ∫ t, (η * exp (β * t) + (b - a) * exp (β * (b - η))) ∂ν := by
      rw [integral_add ((hL.integrable (by fun_prop)).const_mul _) (integrable_const _),
        integral_const_mul]
      simp
    rw [e]
    apply integral_mono_ae (hL.integrable (by have := hh_cont (a := a) (b := b); fun_prop))
      (hL.integrable (by fun_prop))
    filter_upwards [hL.supp] with t ht
    rw [hh_eq ht]
    by_cases h : b - η < t
    · have h1 : (b - t) * exp (β * t) ≤ η * exp (β * t) :=
        mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      have h2 : 0 ≤ (b - a) * exp (β * (b - η)) := by positivity
      linarith
    · push Not at h
      have h1 : exp (β * t) ≤ exp (β * (b - η)) := exp_le_exp.mpr (by nlinarith)
      have h2 : (b - t) * exp (β * t) ≤ (b - a) * exp (β * (b - η)) :=
        mul_le_mul (by linarith [ht.1]) h1 (exp_pos _).le hLpos.le
      have h3 : 0 ≤ η * exp (β * t) := by positivity
      linarith
  have hE : m * exp (β * (b - η / 2)) ≤ E1 ν β := by
    unfold E1
    have e : m * exp (β * (b - η / 2))
        = ∫ t, (Set.Ioc (b - η / 2) b).indicator (fun _ => exp (β * (b - η / 2))) t ∂ν := by
      rw [integral_indicator measurableSet_Ioc, integral_const, smul_eq_mul]
      simp [hmdef, Measure.real]
    rw [e]
    apply integral_mono ((integrable_const _).indicator measurableSet_Ioc)
      (hL.integrable (by fun_prop))
    intro t
    by_cases h : t ∈ Set.Ioc (b - η / 2) b
    · simp only [Set.indicator_of_mem h]
      exact exp_le_exp.mpr (by nlinarith [h.1])
    · simp only [Set.indicator_of_notMem h]
      exact (exp_pos _).le
  have hE1 := E1_pos hL β
  have hx : exp (-(β * η / 2)) ≤ 2 / (β * η) := by
    have h1 : β * η / 2 + 1 ≤ exp (β * η / 2) := add_one_le_exp _
    have h2 : 0 < β * η / 2 := by positivity
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
    have : (2 / (β * η))⁻¹ = β * η / 2 := by field_simp
    rw [this]
    linarith
  unfold cc
  rw [div_le_iff₀ hE1]
  have h4 : (b - a) * exp (β * (b - η))
      ≤ 2 * (b - a) / (m * η * β) * (m * exp (β * (b - η / 2))) := by
    have e1 : exp (β * (b - η)) = exp (β * (b - η / 2)) * exp (-(β * η / 2)) := by
      rw [← exp_add]; ring_nf
    have e2 : 2 * (b - a) / (m * η * β) * (m * exp (β * (b - η / 2)))
        = (b - a) * (exp (β * (b - η / 2)) * (2 / (β * η))) := by
      field_simp
    rw [e1, e2]
    gcongr
  have h5 : 0 ≤ 2 * (b - a) / (m * η * β) := by positivity
  calc N1 ν a b β ≤ η * E1 ν β + (b - a) * exp (β * (b - η)) := hN
    _ ≤ η * E1 ν β + 2 * (b - a) / (m * η * β) * (m * exp (β * (b - η / 2))) := by linarith
    _ ≤ η * E1 ν β + 2 * (b - a) / (m * η * β) * E1 ν β := by gcongr
    _ = _ := by ring

/-- The centred tilted function. -/
noncomputable def gg (ν : Measure ℝ) (a b β t : ℝ) : ℝ := (hh a b t - cc ν a b β) * exp (β * t)

theorem gg_cont (β : ℝ) : Continuous (gg ν a b β) := by
  unfold gg
  have := hh_cont (a := a) (b := b)
  fun_prop

theorem integral_gg (hL : Law ν a b) (β : ℝ) : ∫ t, gg ν a b β t ∂ν = 0 := by
  have h1 : Integrable (fun t : ℝ => hh a b t * exp (β * t)) ν :=
    hL.integrable (by have := hh_cont (a := a) (b := b); fun_prop)
  have h2 : Integrable (fun t : ℝ => cc ν a b β * exp (β * t)) ν := hL.integrable (by fun_prop)
  have : (fun t => gg ν a b β t) = fun t => hh a b t * exp (β * t) - cc ν a b β * exp (β * t) := by
    funext t; unfold gg; ring
  rw [this, integral_sub h1 h2, integral_const_mul]
  show N1 ν a b β - cc ν a b β * E1 ν β = 0
  unfold cc
  field_simp [(E1_pos hL β).ne']
  ring

theorem integral_gg_sq (hL : Law ν a b) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ t, gg ν a b β t ^ 2 ∂ν ≤ (b - a) ^ 2 * exp (2 * (β * b)) := by
  have := hL.prob
  have hint : Integrable (fun t : ℝ => gg ν a b β t ^ 2) ν := hL.integrable ((gg_cont β).pow 2)
  calc ∫ t, gg ν a b β t ^ 2 ∂ν ≤ ∫ t, (b - a) ^ 2 * exp (2 * (β * b)) ∂ν := by
        apply integral_mono_ae hint (integrable_const _)
        filter_upwards [hL.supp] with t ht
        unfold gg
        have h1 : |hh a b t - cc ν a b β| ≤ b - a := by
          rw [abs_le]
          constructor <;>
            linarith [hh_nonneg hL.hab.le t, hh_le (a := a) (b := b) t, cc_nonneg hL β, cc_le hL β]
        have h2 : exp (β * t) ≤ exp (β * b) := exp_le_exp.mpr (by nlinarith [ht.2])
        have h3 : (hh a b t - cc ν a b β) ^ 2 ≤ (b - a) ^ 2 := by
          have := abs_le.mp h1; nlinarith
        have h4 : exp (β * t) ^ 2 ≤ exp (2 * (β * b)) := by
          rw [show (2 : ℝ) * (β * b) = β * b + β * b by ring, exp_add, sq]
          exact mul_le_mul h2 h2 (exp_pos _).le (exp_pos _).le
        rw [mul_pow]
        exact mul_le_mul h3 h4 (sq_nonneg _) (sq_nonneg _)
    _ = _ := by simp

/-- The Laplace transform of `hh` is small for a large parameter, since `b` is not an atom. -/
theorem phi_small (hL : Law ν a b) (hatom : ν {b} = 0) {q : ℝ} (hq : 0 < q) :
    ∃ l : ℝ, 0 < l ∧ ∫ t, exp (-(l * hh a b t)) ∂ν ≤ q := by
  have := hL.prob
  -- an interval at the top with small mass
  obtain ⟨η, hη, hηm⟩ : ∃ η : ℝ, 0 < η ∧ ν.real (Set.Ioc (b - η) b) ≤ q / 2 := by
    have hanti : Antitone fun m : ℕ => Set.Ioc (b - 1 / ((m : ℝ) + 1)) b := by
      intro m1 m2 h12
      apply Set.Ioc_subset_Ioc _ le_rfl
      have : (1 : ℝ) / ((m2 : ℝ) + 1) ≤ 1 / ((m1 : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.succ_le_succ h12
      linarith
    have hinter : ⋂ m : ℕ, Set.Ioc (b - 1 / ((m : ℝ) + 1)) b = {b} := by
      ext t
      simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_singleton_iff]
      constructor
      · intro h
        by_contra hne
        have hlt : t < b := lt_of_le_of_ne (h 0).2 hne
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have := (h m).1
        linarith
      · rintro rfl m
        exact ⟨by have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
                  linarith, le_rfl⟩
    have ht := tendsto_measure_iInter_atTop (μ := ν)
      (s := fun m : ℕ => Set.Ioc (b - 1 / ((m : ℝ) + 1)) b)
      (fun m => measurableSet_Ioc.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hinter, hatom] at ht
    have hev := ht.eventually (gt_mem_nhds (show (0 : ENNReal) < ENNReal.ofReal (q / 2) by
      rw [ENNReal.ofReal_pos]; linarith))
    obtain ⟨m, hm⟩ := hev.exists
    refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hm.le
  refine ⟨2 / (q * η), by positivity, ?_⟩
  set l := 2 / (q * η) with hl
  have hx : exp (-(l * η)) ≤ q / 2 := by
    have h1 : l * η + 1 ≤ exp (l * η) := add_one_le_exp _
    have h2 : l * η = 2 / q := by rw [hl]; field_simp
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
    have : (q / 2)⁻¹ = 2 / q := by field_simp
    rw [this]
    linarith
  have hlpos : 0 < l := by positivity
  calc ∫ t, exp (-(l * hh a b t)) ∂ν
      ≤ ∫ t, (exp (-(l * η)) + (Set.Ioc (b - η) b).indicator (fun _ => (1 : ℝ)) t) ∂ν := by
        apply integral_mono_ae
          (hL.integrable (by have := hh_cont (a := a) (b := b); fun_prop))
          ((integrable_const _).add ((integrable_const _).indicator measurableSet_Ioc))
        filter_upwards [hL.supp] with t ht
        rw [hh_eq ht]
        show exp (-(l * (b - t)))
          ≤ exp (-(l * η)) + (Set.Ioc (b - η) b).indicator (fun _ => (1 : ℝ)) t
        by_cases h : t ∈ Set.Ioc (b - η) b
        · rw [Set.indicator_of_mem h]
          have : exp (-(l * (b - t))) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [ht.2])
          linarith [exp_pos (-(l * η))]
        · rw [Set.indicator_of_notMem h, add_zero]
          have h2 : t ≤ b - η := by
            by_contra hc
            exact h ⟨not_le.mp hc, ht.2⟩
          exact exp_le_exp.mpr (by nlinarith)
    _ = exp (-(l * η)) + ν.real (Set.Ioc (b - η) b) := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ioc),
          integral_indicator measurableSet_Ioc]
        simp [Measure.real]
    _ ≤ q := by linarith

end OneDim

end DP

namespace DP

open MeasureTheory Real OMA.S_arxiv_1806_04220_c2

section Row

variable {X : Type} [Fintype X] {ν : Measure ℝ} {a b : ℝ}

/-- The law of one row of the environment. -/
noncomputable def rowLaw (ν : Measure ℝ) (X : Type) [Fintype X] : Measure (X → ℝ) :=
  Measure.pi fun _ => ν

instance [IsProbabilityMeasure ν] : IsProbabilityMeasure (rowLaw ν X) := by
  unfold rowLaw; infer_instance

theorem ae_row (hL : Law ν a b) : ∀ᵐ r ∂(rowLaw ν X), ∀ x, r x ∈ Set.Icc a b := by
  have := hL.prob
  have : ∀ᶠ r in Filter.pi fun _ : X => ae ν, ∀ x, r x ∈ Set.Icc a b :=
    Filter.eventually_pi fun _ => hL.supp
  exact Measure.ae_pi_le_pi this

theorem integrable_row (hL : Law ν a b) {f : (X → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (rowLaw ν X) := by
  have := hL.prob
  have hK : IsCompact (Set.pi Set.univ fun _ : X => Set.Icc a b) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have h1 : IntegrableOn f (Set.pi Set.univ fun _ : X => Set.Icc a b) (rowLaw ν X) :=
    hf.continuousOn.integrableOn_compact hK
  have h2 : (rowLaw ν X).restrict (Set.pi Set.univ fun _ : X => Set.Icc a b) = rowLaw ν X := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [ae_row hL] with r hr
    exact fun x _ => hr x
  rw [IntegrableOn, h2] at h1
  exact h1

variable [DecidableEq X]

theorem marg1 (hL : Law ν a b) (φ : ℝ → ℝ) (x : X) :
    ∫ r, φ (r x) ∂(rowLaw ν X) = ∫ t, φ t ∂ν := by
  have := hL.prob
  have h := integral_fintype_prod_eq_prod (ι := X) (𝕜 := ℝ) (E := fun _ => ℝ)
    (fun y t => if y = x then φ t else 1) (μ := fun _ => ν)
  have e1 : ∀ r : X → ℝ, ∏ y, (if y = x then φ (r y) else 1) = φ (r x) := by
    intro r
    rw [Finset.prod_eq_single x] <;> simp +contextual
  have e2 : ∏ y : X, ∫ t, (if y = x then φ t else 1) ∂ν = ∫ t, φ t ∂ν := by
    rw [Finset.prod_eq_single x] <;> simp +contextual
  simp only [e1] at h
  rw [← e2, ← h]
  rfl

theorem marg2 (hL : Law ν a b) (φ ψ : ℝ → ℝ) {x y : X} (hxy : x ≠ y) :
    ∫ r, φ (r x) * ψ (r y) ∂(rowLaw ν X) = (∫ t, φ t ∂ν) * ∫ t, ψ t ∂ν := by
  have := hL.prob
  have h := integral_fintype_prod_eq_prod (ι := X) (𝕜 := ℝ) (E := fun _ => ℝ)
    (fun z t => if z = x then φ t else if z = y then ψ t else 1) (μ := fun _ => ν)
  have e1 : ∀ r : X → ℝ, ∏ z, (if z = x then φ (r z) else if z = y then ψ (r z) else 1)
      = φ (r x) * ψ (r y) := by
    intro r
    rw [Finset.prod_eq_mul x y hxy]
    · simp [hxy.symm]
    · intro c _ hc; simp [hc.1, hc.2]
    · simp
    · simp
  have e2 : ∏ z : X, ∫ t, (if z = x then φ t else if z = y then ψ t else 1) ∂ν
      = (∫ t, φ t ∂ν) * ∫ t, ψ t ∂ν := by
    rw [Finset.prod_eq_mul x y hxy]
    · simp [hxy.symm]
    · intro c _ hc; simp [hc.1, hc.2]
    · simp
    · simp
  simp only [e1] at h
  rw [← e2, ← h]
  rfl

theorem abs_integral_le_sqrt {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D : Ω → ℝ} (h1 : Integrable D μ) (h2 : Integrable (fun r => D r ^ 2) μ) :
    ∫ r, |D r| ∂μ ≤ sqrt (∫ r, D r ^ 2 ∂μ) := by
  set m := ∫ r, |D r| ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg fun _ => abs_nonneg _
  apply Real.le_sqrt_of_sq_le
  have h3 : 0 ≤ ∫ r, (D r ^ 2 - 2 * m * |D r| + m ^ 2) ∂μ := by
    apply integral_nonneg
    intro r
    have : D r ^ 2 = |D r| ^ 2 := (sq_abs _).symm
    show 0 ≤ D r ^ 2 - 2 * m * |D r| + m ^ 2
    rw [this]; nlinarith [sq_nonneg (|D r| - m)]
  have i1 : Integrable (fun r => 2 * m * |D r|) μ := h1.abs.const_mul _
  have e : ∫ r, (D r ^ 2 - 2 * m * |D r| + m ^ 2) ∂μ = (∫ r, D r ^ 2 ∂μ) - 2 * m * m + m ^ 2 := by
    rw [integral_add (f := fun r => D r ^ 2 - 2 * m * |D r|) (g := fun _ => m ^ 2) (h2.sub i1)
      (integrable_const _), integral_sub (f := fun r => D r ^ 2) (g := fun r => 2 * m * |D r|) h2 i1,
      integral_const_mul, ← hm]
    simp
  rw [e] at h3
  nlinarith

theorem rowCore (hL : Law ν a b) {β : ℝ} (hβ : 0 ≤ β) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hS : 0 < ∑ x, w x) :
    ∫ r, |(∑ x, w x * (hh a b (r x) * exp (β * r x))) / (∑ x, w x * exp (β * r x)) - cc ν a b β|
        ∂(rowLaw ν X)
      ≤ (b - a) * exp (β * (b - a)) * sqrt (∑ x, w x ^ 2) / ∑ x, w x := by
  have := hL.prob
  have hLpos : 0 < b - a := sub_pos.mpr hL.hab
  set S := ∑ x, w x with hSdef
  have hBpos : ∀ r : X → ℝ, 0 < ∑ x, w x * exp (β * r x) := by
    intro r
    obtain ⟨x, -, hx⟩ : ∃ x ∈ Finset.univ, 0 < w x := by
      by_contra hcon
      push Not at hcon
      have : S ≤ 0 := Finset.sum_nonpos fun x hx => hcon x hx
      linarith
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hw y) (exp_pos _).le)
      ⟨x, Finset.mem_univ _, mul_pos hx (exp_pos _)⟩
  have hcontB : Continuous fun r : X → ℝ => ∑ x, w x * exp (β * r x) := by fun_prop
  have hcontA : Continuous fun r : X → ℝ => ∑ x, w x * (hh a b (r x) * exp (β * r x)) := by
    have := hh_cont (a := a) (b := b)
    fun_prop
  have hcontD : Continuous fun r : X → ℝ => ∑ x, w x * gg ν a b β (r x) := by
    have := gg_cont (ν := ν) (a := a) (b := b) β
    fun_prop
  have hD : ∀ r : X → ℝ, (∑ x, w x * (hh a b (r x) * exp (β * r x)))
      - cc ν a b β * ∑ x, w x * exp (β * r x) = ∑ x, w x * gg ν a b β (r x) := by
    intro r
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold gg; ring
  have hintL : Integrable (fun r : X → ℝ =>
      |(∑ x, w x * (hh a b (r x) * exp (β * r x))) / (∑ x, w x * exp (β * r x)) - cc ν a b β|)
      (rowLaw ν X) := by
    apply integrable_row hL
    exact ((hcontA.div hcontB fun r => (hBpos r).ne').sub continuous_const).abs
  have hintD : Integrable (fun r : X → ℝ => ∑ x, w x * gg ν a b β (r x)) (rowLaw ν X) :=
    integrable_row hL hcontD
  have hintD2 : Integrable (fun r : X → ℝ => (∑ x, w x * gg ν a b β (r x)) ^ 2) (rowLaw ν X) :=
    integrable_row hL (hcontD.pow 2)
  have hBmin : 0 < exp (β * a) * S := mul_pos (exp_pos _) hS
  have step1 : ∫ r, |(∑ x, w x * (hh a b (r x) * exp (β * r x))) / (∑ x, w x * exp (β * r x))
        - cc ν a b β| ∂(rowLaw ν X)
      ≤ ∫ r, |∑ x, w x * gg ν a b β (r x)| / (exp (β * a) * S) ∂(rowLaw ν X) := by
    apply integral_mono_ae hintL (hintD.abs.div_const _)
    filter_upwards [ae_row hL] with r hr
    have hB : exp (β * a) * S ≤ ∑ x, w x * exp (β * r x) := by
      rw [hSdef, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (hw x)
      apply exp_le_exp.mpr
      nlinarith [(hr x).1]
    have e : (∑ x, w x * (hh a b (r x) * exp (β * r x))) / (∑ x, w x * exp (β * r x)) - cc ν a b β
        = (∑ x, w x * gg ν a b β (r x)) / (∑ x, w x * exp (β * r x)) := by
      rw [← hD r]
      field_simp [(hBpos r).ne']
    show |_| ≤ |_| / _
    rw [e, abs_div, abs_of_pos (hBpos r)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hBmin hB
  have step2 : ∫ r, (∑ x, w x * gg ν a b β (r x)) ^ 2 ∂(rowLaw ν X)
      ≤ (b - a) ^ 2 * exp (2 * (β * b)) * ∑ x, w x ^ 2 := by
    have e : ∀ r : X → ℝ, (∑ x, w x * gg ν a b β (r x)) ^ 2
        = ∑ x, ∑ y, w x * w y * (gg ν a b β (r x) * gg ν a b β (r y)) := by
      intro r
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp only [e]
    have hi : ∀ x y : X, Integrable
        (fun r : X → ℝ => w x * w y * (gg ν a b β (r x) * gg ν a b β (r y))) (rowLaw ν X) := by
      intro x y
      apply integrable_row hL
      have := gg_cont (ν := ν) (a := a) (b := b) β
      fun_prop
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [integral_finsetSum _ fun y _ => hi x y]
    rw [Finset.sum_eq_single x]
    · rw [integral_const_mul]
      have : ∫ r : X → ℝ, gg ν a b β (r x) * gg ν a b β (r x) ∂(rowLaw ν X)
          = ∫ t, gg ν a b β t ^ 2 ∂ν := by
        rw [← marg1 hL (fun t => gg ν a b β t ^ 2) x]
        congr 1; funext r; ring
      rw [this]
      have h4 := integral_gg_sq hL hβ
      have : 0 ≤ w x * w x := mul_nonneg (hw x) (hw x)
      nlinarith
    · intro y _ hy
      rw [integral_const_mul, marg2 hL (gg ν a b β) (gg ν a b β) (Ne.symm hy), integral_gg hL]
      simp
    · simp
  calc _ ≤ ∫ r, |∑ x, w x * gg ν a b β (r x)| / (exp (β * a) * S) ∂(rowLaw ν X) := step1
    _ = (∫ r, |∑ x, w x * gg ν a b β (r x)| ∂(rowLaw ν X)) / (exp (β * a) * S) :=
        integral_div _ _
    _ ≤ sqrt (∫ r, (∑ x, w x * gg ν a b β (r x)) ^ 2 ∂(rowLaw ν X)) / (exp (β * a) * S) := by
        gcongr
        exact abs_integral_le_sqrt _ hintD hintD2
    _ ≤ sqrt ((b - a) ^ 2 * exp (2 * (β * b)) * ∑ x, w x ^ 2) / (exp (β * a) * S) := by
        gcongr
    _ = (b - a) * exp (β * (b - a)) * sqrt (∑ x, w x ^ 2) / S := by
        have e1 : (b - a) ^ 2 * exp (2 * (β * b)) * ∑ x, w x ^ 2
            = ((b - a) * exp (β * b)) ^ 2 * ∑ x, w x ^ 2 := by
          rw [mul_pow, ← exp_nat_mul]; norm_num
        rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        have e2 : exp (β * (b - a)) = exp (β * b) / exp (β * a) := by
          rw [← exp_sub]; ring_nf
        rw [e2]
        field_simp

end Row

end DP

namespace DP

open MeasureTheory Real OMA.S_arxiv_1806_04220_c2

section Env


variable {P X : Type} [Fintype P] [Fintype X] [DecidableEq X] {n : ℕ}
variable (s : P → Fin n → X) (a b β : ℝ)

/-- Weight of a path. -/
noncomputable def wt (ω : Fin n → X → ℝ) (p : P) : ℝ := exp (β * ∑ k, ω k (s p k))
/-- Partition function. -/
noncomputable def ZZ (ω : Fin n → X → ℝ) : ℝ := ∑ p, wt s β ω p
/-- Gibbs probability of a path. -/
noncomputable def gb (ω : Fin n → X → ℝ) (p : P) : ℝ := wt s β ω p / ZZ s β ω
/-- Weight of a path with row `k` left out. -/
noncomputable def wrest (k : Fin n) (ω : Fin n → X → ℝ) (p : P) : ℝ :=
  exp (β * ∑ j, if j = k then 0 else ω j (s p j))
/-- Total weight (row `k` left out) of the paths through `x` at time `k`. -/
noncomputable def av (k : Fin n) (ω : Fin n → X → ℝ) (x : X) : ℝ :=
  ∑ p, if s p k = x then wrest s β k ω p else 0
/-- Gibbs mean of `hh` of the environment at the site visited at time `k`. -/
noncomputable def gam (k : Fin n) (ω : Fin n → X → ℝ) : ℝ :=
  ∑ p, gb s β ω p * hh a b (ω k (s p k))
/-- Probability that the path is at `x` at time `k`. -/
noncomputable def th (k : Fin n) (ω : Fin n → X → ℝ) (x : X) : ℝ :=
  ∑ p, if s p k = x then gb s β ω p else 0
/-- Probability that two independent paths meet at time `k`. -/
noncomputable def al (k : Fin n) (ω : Fin n → X → ℝ) : ℝ := ∑ x, th s β k ω x ^ 2
/-- The same for the measure with row `k` set to zero. -/
noncomputable def zq (k : Fin n) (ω : Fin n → X → ℝ) : ℝ :=
  (∑ x, av s β k ω x ^ 2) / (∑ x, av s β k ω x) ^ 2

theorem wt_pos (ω : Fin n → X → ℝ) (p : P) : 0 < wt s β ω p := exp_pos _

theorem ZZ_pos [Nonempty P] (ω : Fin n → X → ℝ) : 0 < ZZ s β ω :=
  Finset.sum_pos (fun p _ => wt_pos s β ω p) Finset.univ_nonempty

theorem gb_pos [Nonempty P] (ω : Fin n → X → ℝ) (p : P) : 0 < gb s β ω p :=
  div_pos (wt_pos s β ω p) (ZZ_pos s β ω)

theorem gb_sum [Nonempty P] (ω : Fin n → X → ℝ) : ∑ p, gb s β ω p = 1 := by
  unfold gb
  rw [← Finset.sum_div]
  exact div_self (ZZ_pos s β ω).ne'

/-- Summing over paths by the site at time `k`. -/
theorem fib (k : Fin n) (f : P → ℝ) (g : X → ℝ) :
    ∑ p, f p * g (s p k) = ∑ x, (∑ p, if s p k = x then f p else 0) * g x := by
  have : ∀ p, f p * g (s p k) = ∑ x, (if s p k = x then f p else 0) * g x := by
    intro p
    rw [Finset.sum_eq_single (s p k)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [this]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

theorem wt_split (k : Fin n) (ω : Fin n → X → ℝ) (p : P) :
    wt s β ω p = wrest s β k ω p * exp (β * ω k (s p k)) := by
  unfold wt wrest
  rw [← exp_add, ← mul_add]
  congr 2
  have : ∀ j, ω j (s p j) = (if j = k then 0 else ω j (s p j)) + (if j = k then ω j (s p j) else 0) := by
    intro j; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
  simp

theorem ZZ_eq (k : Fin n) (ω : Fin n → X → ℝ) :
    ZZ s β ω = ∑ x, av s β k ω x * exp (β * ω k x) := by
  unfold ZZ av
  rw [← fib s k (fun p => wrest s β k ω p) (fun x => exp (β * ω k x))]
  exact Finset.sum_congr rfl fun p _ => wt_split s β k ω p

theorem wrest_pos (k : Fin n) (ω : Fin n → X → ℝ) (p : P) : 0 < wrest s β k ω p := exp_pos _

theorem av_nonneg (k : Fin n) (ω : Fin n → X → ℝ) (x : X) : 0 ≤ av s β k ω x :=
  Finset.sum_nonneg fun p _ => by split_ifs; exacts [(wrest_pos s β k ω p).le, le_rfl]

theorem av_sum_pos [Nonempty P] (k : Fin n) (ω : Fin n → X → ℝ) : 0 < ∑ x, av s β k ω x := by
  have := fib s k (fun p => wrest s β k ω p) (fun _ => 1)
  simp only [mul_one] at this
  unfold av
  rw [← this]
  exact Finset.sum_pos (fun p _ => wrest_pos s β k ω p) Finset.univ_nonempty

theorem wrest_update (k : Fin n) (ω : Fin n → X → ℝ) (r : X → ℝ) (p : P) :
    wrest s β k (Function.update ω k r) p = wrest s β k ω p := by
  unfold wrest
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · rw [Function.update_of_ne h]

theorem av_update (k : Fin n) (ω : Fin n → X → ℝ) (r : X → ℝ) :
    av s β k (Function.update ω k r) = av s β k ω := by
  funext x
  unfold av
  simp only [wrest_update]

theorem zq_update (k : Fin n) (ω : Fin n → X → ℝ) (r : X → ℝ) :
    zq s β k (Function.update ω k r) = zq s β k ω := by
  unfold zq
  rw [av_update]

theorem gam_eq (k : Fin n) (ω : Fin n → X → ℝ) :
    gam s a b β k ω = (∑ x, av s β k ω x * (hh a b (ω k x) * exp (β * ω k x))) /
      ∑ x, av s β k ω x * exp (β * ω k x) := by
  rw [← ZZ_eq]
  unfold gam gb av
  rw [← fib s k (fun p => wrest s β k ω p) (fun x => hh a b (ω k x) * exp (β * ω k x)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [wt_split s β k ω p]
  ring

theorem th_eq (k : Fin n) (ω : Fin n → X → ℝ) (x : X) :
    th s β k ω x = av s β k ω x * exp (β * ω k x) / ZZ s β ω := by
  unfold th gb av
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · rw [wt_split s β k ω p, h]
  · simp

theorem th_nonneg [Nonempty P] (k : Fin n) (ω : Fin n → X → ℝ) (x : X) : 0 ≤ th s β k ω x :=
  Finset.sum_nonneg fun p _ => by split_ifs; exacts [(gb_pos s β ω p).le, le_rfl]

theorem th_sum [Nonempty P] (k : Fin n) (ω : Fin n → X → ℝ) : ∑ x, th s β k ω x = 1 := by
  have := fib s k (fun p => gb s β ω p) (fun _ => 1)
  simp only [mul_one] at this
  unfold th
  rw [← this, gb_sum]

theorem al_ge_card [Nonempty P] (k : Fin n) (ω : Fin n → X → ℝ) :
    1 ≤ (Fintype.card X : ℝ) * al s β k ω := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset X)) (f := fun x => th s β k ω x)
  rw [th_sum] at this
  simpa [al] using this

theorem al_ge_zq [Nonempty P] (hβ : 0 ≤ β) (k : Fin n) (ω : Fin n → X → ℝ)
    (hω : ∀ x, ω k x ∈ Set.Icc a b) :
    exp (-(2 * (β * (b - a)))) * zq s β k ω ≤ al s β k ω := by
  set S := ∑ x, av s β k ω x with hS
  have hSpos : 0 < S := av_sum_pos s β k ω
  have hZ : ZZ s β ω ≤ exp (β * b) * S := by
    rw [ZZ_eq s β k, hS, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [(hω x).2])) (av_nonneg s β k ω x)
  have hZpos := ZZ_pos s β ω
  unfold al zq
  rw [← hS, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [th_eq]
  have h1 : exp (β * a) ≤ exp (β * ω k x) := exp_le_exp.mpr (by nlinarith [(hω x).1])
  have ha := av_nonneg s β k ω x
  have h2 : exp (-(β * (b - a))) * (av s β k ω x / S)
      ≤ av s β k ω x * exp (β * ω k x) / ZZ s β ω := by
    rw [le_div_iff₀ hZpos]
    have e2 : exp (-(β * (b - a))) * exp (β * b) = exp (β * a) := by
      rw [← exp_add]; ring_nf
    calc exp (-(β * (b - a))) * (av s β k ω x / S) * ZZ s β ω
        ≤ exp (-(β * (b - a))) * (av s β k ω x / S) * (exp (β * b) * S) := by
          apply mul_le_mul_of_nonneg_left hZ
          exact mul_nonneg (exp_pos _).le (div_nonneg ha hSpos.le)
      _ = av s β k ω x * exp (β * a) := by
          rw [← e2]; field_simp
      _ ≤ av s β k ω x * exp (β * ω k x) := mul_le_mul_of_nonneg_left h1 ha
  have h3 : 0 ≤ exp (-(β * (b - a))) * (av s β k ω x / S) :=
    mul_nonneg (exp_pos _).le (div_nonneg ha hSpos.le)
  have e4 : exp (-(2 * (β * (b - a)))) = exp (-(β * (b - a))) ^ 2 := by
    rw [← exp_nat_mul]; ring_nf
  calc exp (-(2 * (β * (b - a)))) * (av s β k ω x ^ 2 / S ^ 2)
      = (exp (-(β * (b - a))) * (av s β k ω x / S)) ^ 2 := by rw [e4]; ring
    _ ≤ _ := pow_le_pow_left₀ h3 h2 2

theorem gam_mem [Nonempty P] (hab : a ≤ b) (k : Fin n) (ω : Fin n → X → ℝ) :
    gam s a b β k ω ∈ Set.Icc (0 : ℝ) (b - a) := by
  constructor
  · exact Finset.sum_nonneg fun p _ => mul_nonneg (gb_pos s β ω p).le (hh_nonneg hab _)
  · calc gam s a b β k ω ≤ ∑ p, gb s β ω p * (b - a) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hh_le _) (gb_pos s β ω p).le
      _ = b - a := by rw [← Finset.sum_mul, gb_sum]; ring

end Env

end DP

namespace DP

open MeasureTheory Real OMA.S_arxiv_1806_04220_c2

section Env2


variable {P X : Type} [Fintype P] [Fintype X] [DecidableEq X] {n : ℕ}
variable {ν : Measure ℝ} (s : P → Fin n → X) (a b β : ℝ)

/-- The law of the environment. -/
noncomputable def envL (ν : Measure ℝ) (X : Type) [Fintype X] (n : ℕ) : Measure (Fin n → X → ℝ) :=
  Measure.pi fun _ => rowLaw ν X

instance [IsProbabilityMeasure ν] : IsProbabilityMeasure (envL ν X n) := by
  unfold envL; infer_instance

theorem ae_env (hL : Law ν a b) : ∀ᵐ ω ∂(envL ν X n), ∀ k x, ω k x ∈ Set.Icc a b := by
  have := hL.prob
  have : ∀ᶠ ω in Filter.pi fun _ : Fin n => ae (rowLaw ν X), ∀ k x, ω k x ∈ Set.Icc a b :=
    Filter.eventually_pi fun _ => ae_row hL
  exact Measure.ae_pi_le_pi this

/-- Integrating out row `k` first. -/
theorem row_bound [IsProbabilityMeasure ν] (k : Fin n) (F : (Fin n → X → ℝ) → ℝ)
    (hF : Measurable F) (C c : ℝ)
    (hC : ∀ ω, |F ω| ≤ C) (hb : ∀ ω, ∫ r, F (Function.update ω k r) ∂(rowLaw ν X) ≤ c) :
    ∫ ω, F ω ∂(envL ν X n) ≤ c := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X → ℝ) k
    have hmp : MeasurePreserving e (envL ν X (m + 1))
        ((rowLaw ν X).prod (Measure.pi fun _ : Fin m => rowLaw ν X)) :=
      measurePreserving_piFinSuccAbove (fun _ => rowLaw ν X) k
    have h1 : ∫ ω, F ω ∂(envL ν X (m + 1))
        = ∫ z, F (e.symm z) ∂((rowLaw ν X).prod (Measure.pi fun _ : Fin m => rowLaw ν X)) := by
      rw [← hmp.integral_comp' (fun z => F (e.symm z))]
      simp
    have hint : Integrable (fun z => F (e.symm z))
        ((rowLaw ν X).prod (Measure.pi fun _ : Fin m => rowLaw ν X)) :=
      Integrable.of_bound (hF.comp e.symm.measurable).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC _)
    rw [h1, integral_prod_symm _ hint]
    calc ∫ ω', ∫ r, F (e.symm (r, ω')) ∂(rowLaw ν X) ∂(Measure.pi fun _ : Fin m => rowLaw ν X)
        ≤ ∫ ω', c ∂(Measure.pi fun _ : Fin m => rowLaw ν X) := by
          apply integral_mono hint.integral_prod_right (integrable_const _)
          intro ω'
          obtain ⟨ω0, hω0⟩ : ∃ ω0 : Fin (m + 1) → X → ℝ,
              ∀ r, e.symm (r, ω') = Function.update ω0 k r := by
            refine ⟨Fin.insertNth (α := fun _ => X → ℝ) k (0 : X → ℝ) ω', fun r => ?_⟩
            show Fin.insertNth (α := fun _ => X → ℝ) k r ω' = _
            rw [Fin.update_insertNth]
          simp only [hω0]
          exact hb _
      _ = c := by simp

theorem gam_row [Nonempty P] (hL : Law ν a b) (hβ : 0 ≤ β) (k : Fin n) (ω : Fin n → X → ℝ) :
    ∫ r, |gam s a b β k (Function.update ω k r) - cc ν a b β| ∂(rowLaw ν X)
      ≤ (b - a) * exp (β * (b - a)) * sqrt (zq s β k ω) := by
  have h := rowCore hL hβ (av s β k ω) (av_nonneg s β k ω) (av_sum_pos s β k ω)
  have e : ∀ r : X → ℝ, gam s a b β k (Function.update ω k r)
      = (∑ x, av s β k ω x * (hh a b (r x) * exp (β * r x)))
        / ∑ x, av s β k ω x * exp (β * r x) := by
    intro r
    rw [gam_eq, av_update]
    simp
  simp only [e]
  have : sqrt (zq s β k ω) = sqrt (∑ x, av s β k ω x ^ 2) / ∑ x, av s β k ω x := by
    unfold zq
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (av_sum_pos s β k ω).le]
  rw [this, ← mul_div_assoc]
  exact h

theorem cont_gb [Nonempty P] (p : P) : Continuous fun ω : Fin n → X → ℝ => gb s β ω p := by
  unfold gb ZZ wt
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro ω
  exact (ZZ_pos s β ω).ne'

theorem cont_gam [Nonempty P] (k : Fin n) :
    Continuous fun ω : Fin n → X → ℝ => gam s a b β k ω := by
  unfold gam
  have := cont_gb s β
  have := hh_cont (a := a) (b := b)
  fun_prop

theorem cont_zq [Nonempty P] (k : Fin n) : Continuous fun ω : Fin n → X → ℝ => zq s β k ω := by
  unfold zq
  have hav : ∀ x, Continuous fun ω : Fin n → X → ℝ => av s β k ω x := by
    intro x
    unfold av
    apply continuous_finsetSum
    intro p _
    split_ifs
    · unfold wrest
      apply Real.continuous_exp.comp
      apply Continuous.mul continuous_const
      apply continuous_finsetSum
      intro j _
      split_ifs
      · exact continuous_const
      · fun_prop
    · exact continuous_const
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro ω
  exact (pow_pos (av_sum_pos s β k ω) 2).ne'

/-- The deviation of `gam` from its centre, on rows with small `zq`. -/
noncomputable def FF (ν : Measure ℝ) (ε : ℝ) (k : Fin n) (ω : Fin n → X → ℝ) : ℝ :=
  if zq s β k ω ≤ ε then |gam s a b β k ω - cc ν a b β| else 0

theorem FF_meas [Nonempty P] (ε : ℝ) (k : Fin n) : Measurable (FF s a b β ν ε k) := by
  unfold FF
  exact Measurable.ite (measurableSet_le (cont_zq s β k).measurable measurable_const)
    ((cont_gam s a b β k).sub continuous_const).abs.measurable measurable_const

theorem FF_nonneg (ε : ℝ) (k : Fin n) (ω : Fin n → X → ℝ) : 0 ≤ FF s a b β ν ε k ω := by
  unfold FF; split_ifs; exacts [abs_nonneg _, le_rfl]

theorem FF_bdd [Nonempty P] (hL : Law ν a b) (ε : ℝ) (k : Fin n) (ω : Fin n → X → ℝ) :
    |FF s a b β ν ε k ω| ≤ b - a := by
  rw [abs_of_nonneg (FF_nonneg s a b β ε k ω)]
  unfold FF
  have := gam_mem s a b β hL.hab.le k ω
  split_ifs
  · rw [abs_le]; constructor <;> linarith [this.1, this.2, cc_nonneg hL β, cc_le hL β]
  · linarith [hL.hab]

theorem FF_int [Nonempty P] (hL : Law ν a b) (ε : ℝ) (k : Fin n) :
    Integrable (FF s a b β ν ε k) (envL ν X n) := by
  have := hL.prob
  exact Integrable.of_bound (FF_meas s a b β ε k).aestronglyMeasurable (b - a)
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact FF_bdd s a b β hL ε k ω)

theorem exp_FF [Nonempty P] (hL : Law ν a b) (hβ : 0 ≤ β) (k : Fin n) {ε : ℝ} (_hε : 0 ≤ ε) :
    ∫ ω, FF s a b β ν ε k ω ∂(envL ν X n) ≤ (b - a) * exp (β * (b - a)) * sqrt ε := by
  have := hL.prob
  have hLpos : 0 < b - a := sub_pos.mpr hL.hab
  apply row_bound k _ (FF_meas s a b β ε k) (b - a) _ (FF_bdd s a b β hL ε k)
  intro ω
  unfold FF
  simp only [zq_update]
  by_cases h : zq s β k ω ≤ ε
  · simp only [h, if_true]
    calc _ ≤ (b - a) * exp (β * (b - a)) * sqrt (zq s β k ω) := gam_row s a b β hL hβ k ω
      _ ≤ (b - a) * exp (β * (b - a)) * sqrt ε := by gcongr
  · simp only [h, if_false, integral_zero]
    positivity

/-- Sum of `hh` of the environment along the path `p` over the times in `A`. -/
noncomputable def psi (p : P) (A : Finset (Fin n)) (ω : Fin n → X → ℝ) : ℝ :=
  ∑ k ∈ A, hh a b (ω k (s p k))

theorem chern (hL : Law ν a b) (p : P) (A : Finset (Fin n)) {l : ℝ} (hl : 0 < l) (c : ℝ) :
    (envL ν X n).real {ω | psi s a b p A ω ≤ c}
      ≤ exp (l * c) * (∫ t, exp (-(l * hh a b t)) ∂ν) ^ A.card := by
  have := hL.prob
  set f : (Fin n → X → ℝ) → ℝ := fun ω => exp (-(l * psi s a b p A ω)) with hf
  have hfprod : ∀ ω, f ω = ∏ k, (if k ∈ A then exp (-(l * hh a b (ω k (s p k)))) else 1) := by
    intro ω
    simp only [hf, psi]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum, Finset.prod_ite_mem, Finset.univ_inter]
  have hint : ∫ ω, f ω ∂(envL ν X n) = (∫ t, exp (-(l * hh a b t)) ∂ν) ^ A.card := by
    simp only [hfprod]
    have h := integral_fintype_prod_eq_prod (ι := Fin n) (𝕜 := ℝ) (E := fun _ => X → ℝ)
      (fun k r => if k ∈ A then exp (-(l * hh a b (r (s p k)))) else 1) (μ := fun _ => rowLaw ν X)
    have h2 : ∀ k, ∫ r : X → ℝ, (if k ∈ A then exp (-(l * hh a b (r (s p k)))) else 1) ∂(rowLaw ν X)
        = if k ∈ A then ∫ t, exp (-(l * hh a b t)) ∂ν else 1 := by
      intro k
      split_ifs
      · exact marg1 hL (fun t => exp (-(l * hh a b t))) (s p k)
      · simp
    simp only [h2] at h
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const] at h
    exact h
  have hpsi : ∀ ω, 0 ≤ psi s a b p A ω :=
    fun ω => Finset.sum_nonneg fun k _ => hh_nonneg hL.hab.le _
  have hfint : Integrable f (envL ν X n) := by
    have hc : Continuous f := by
      simp only [hf, psi]
      have := hh_cont (a := a) (b := b)
      fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (by nlinarith [hpsi ω])
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := envL ν X n) (f := f)
    (Filter.Eventually.of_forall fun ω => (exp_pos _).le) hfint (exp (-(l * c)))
  have hsub : {ω | psi s a b p A ω ≤ c} ⊆ {ω | exp (-(l * c)) ≤ f ω} := by
    intro ω h
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h hl.le))
  have h3 : exp (-(l * c)) * (envL ν X n).real {ω | psi s a b p A ω ≤ c}
      ≤ (∫ t, exp (-(l * hh a b t)) ∂ν) ^ A.card := by
    calc _ ≤ exp (-(l * c)) * (envL ν X n).real {ω | exp (-(l * c)) ≤ f ω} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top (envL ν X n) _))
            (exp_pos _).le
      _ ≤ ∫ ω, f ω ∂(envL ν X n) := hm
      _ = _ := hint
  calc (envL ν X n).real {ω | psi s a b p A ω ≤ c}
      = exp (l * c) * (exp (-(l * c)) * (envL ν X n).real {ω | psi s a b p A ω ≤ c}) := by
        rw [← mul_assoc, ← exp_add]; simp
    _ ≤ _ := by gcongr

theorem bad_bound [Nonempty P] (hL : Law ν a b) {M : ℝ} (hM : 1 ≤ M)
    (hcard : (Fintype.card P : ℝ) ≤ M ^ n) {l : ℝ} (hlpos : 0 < l)
    (hφ : ∫ t, exp (-(l * hh a b t)) ∂ν ≤ (1 / (2 * M * exp 2)) ^ 2) :
    (envL ν X n).real {ω | ∃ A : Finset (Fin n), n ≤ 2 * A.card ∧
        ∃ p, psi s a b p A ω ≤ 1 / l * n} ≤ exp (-(n : ℝ)) := by
  have := hL.prob
  set q0 := 1 / (2 * M * exp 2) with hq0
  have hq0pos : 0 < q0 := by positivity
  have hq01 : q0 ≤ 1 := by
    rw [hq0, div_le_one (by positivity)]
    have : 1 ≤ exp 2 := one_le_exp (by norm_num)
    nlinarith
  have hφ0 : 0 ≤ ∫ t, exp (-(l * hh a b t)) ∂ν := integral_nonneg fun t => (exp_pos _).le
  have hsub : {ω | ∃ A : Finset (Fin n), n ≤ 2 * A.card ∧ ∃ p, psi s a b p A ω ≤ 1 / l * n}
      ⊆ ⋃ A ∈ (Finset.univ.filter fun A : Finset (Fin n) => n ≤ 2 * A.card),
          ⋃ p ∈ (Finset.univ : Finset P), {ω | psi s a b p A ω ≤ 1 / l * n} := by
    rintro ω ⟨A, hA, p, hp⟩
    exact Set.mem_iUnion₂.mpr ⟨A, by simp [hA], Set.mem_iUnion₂.mpr ⟨p, Finset.mem_univ _, hp⟩⟩
  have hone : ∀ A ∈ (Finset.univ.filter fun A : Finset (Fin n) => n ≤ 2 * A.card), ∀ p : P,
      (envL ν X n).real {ω | psi s a b p A ω ≤ 1 / l * n} ≤ exp n * q0 ^ n := by
    intro A hA p
    have hA' : n ≤ 2 * A.card := (Finset.mem_filter.mp hA).2
    calc _ ≤ exp (l * (1 / l * n)) * (∫ t, exp (-(l * hh a b t)) ∂ν) ^ A.card :=
          chern s a b hL p A hlpos _
      _ ≤ exp (l * (1 / l * n)) * (q0 ^ 2) ^ A.card := by
          gcongr
      _ = exp n * q0 ^ (2 * A.card) := by
          rw [← pow_mul]
          congr 2
          field_simp
      _ ≤ exp n * q0 ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0pos.le hq01 hA') (exp_pos _).le
  have hcardA : ((Finset.univ.filter fun A : Finset (Fin n) => n ≤ 2 * A.card).card : ℝ)
      ≤ 2 ^ n := by
    have : (Finset.univ.filter fun A : Finset (Fin n) => n ≤ 2 * A.card).card ≤ 2 ^ n := by
      calc _ ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_filter_le _ _
        _ = 2 ^ n := by simp
    exact_mod_cast this
  have hc0 : 0 ≤ exp n * q0 ^ n := by positivity
  calc _ ≤ (envL ν X n).real (⋃ A ∈ (Finset.univ.filter fun A : Finset (Fin n) => n ≤ 2 * A.card),
          ⋃ p ∈ (Finset.univ : Finset P), {ω | psi s a b p A ω ≤ 1 / l * n}) :=
        measureReal_mono hsub (measure_ne_top (envL ν X n) _)
    _ ≤ ∑ A ∈ (Finset.univ.filter fun A : Finset (Fin n) => n ≤ 2 * A.card),
          (envL ν X n).real (⋃ p ∈ (Finset.univ : Finset P), {ω | psi s a b p A ω ≤ 1 / l * n}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ A ∈ (Finset.univ.filter fun A : Finset (Fin n) => n ≤ 2 * A.card),
          ((Fintype.card P : ℝ) * (exp n * q0 ^ n)) := by
        apply Finset.sum_le_sum
        intro A hA
        calc _ ≤ ∑ p ∈ (Finset.univ : Finset P),
                (envL ν X n).real {ω | psi s a b p A ω ≤ 1 / l * n} :=
              measureReal_biUnion_finset_le _ _
          _ ≤ ∑ p ∈ (Finset.univ : Finset P), exp n * q0 ^ n :=
              Finset.sum_le_sum fun p _ => hone A hA p
          _ = _ := by simp
    _ = ((Finset.univ.filter fun A : Finset (Fin n) => n ≤ 2 * A.card).card : ℝ)
          * ((Fintype.card P : ℝ) * (exp n * q0 ^ n)) := by simp
    _ ≤ 2 ^ n * (M ^ n * (exp n * q0 ^ n)) := by gcongr
    _ = exp (-(n : ℝ)) := by
        have e1 : exp (n : ℝ) = exp 1 ^ n := by rw [← exp_nat_mul]; simp
        have e2 : exp (-(n : ℝ)) = (exp 1)⁻¹ ^ n := by
          rw [← exp_neg, ← exp_nat_mul]; simp
        rw [e1, e2, ← mul_pow, ← mul_pow, ← mul_pow]
        congr 1
        rw [hq0]
        have e3 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
        rw [e3]
        field_simp

end Env2

end DP

namespace DP

open MeasureTheory Real OMA.S_arxiv_1806_04220_c2

section Env3

variable {P X : Type} [Fintype P] [Fintype X] [DecidableEq X] {n : ℕ}
variable {ν : Measure ℝ} (s : P → Fin n → X) (a b β : ℝ)

theorem absBound [Nonempty P] (hL : Law ν a b) {M : ℝ} (hM : 1 ≤ M)
    (hcard : (Fintype.card P : ℝ) ≤ M ^ n) (hn : 1 ≤ n) {l : ℝ} (hlpos : 0 < l)
    (hφ : ∫ t, exp (-(l * hh a b t)) ∂ν ≤ (1 / (2 * M * exp 2)) ^ 2)
    (hβ : 0 ≤ β) (hcc : cc ν a b β ≤ 1 / l / 2) {δ : ℝ} (hδ : 0 < δ) :
    (envL ν X n).real {ω | (∑ k, al s β k ω) / n ≤ δ}
      ≤ exp (-(n : ℝ)) + 8 * (b - a) * l * exp (2 * (β * (b - a))) * sqrt δ := by
  have := hL.prob
  have hLpos : 0 < b - a := sub_pos.mpr hL.hab
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hee : exp (-(2 * (β * (b - a)))) * exp (2 * (β * (b - a))) = 1 := by
    rw [← exp_add]; simp
  set ε := 2 * exp (2 * (β * (b - a))) * δ with hε
  have hεpos : 0 < ε := by positivity
  set t := 1 / l * (n : ℝ) with ht
  have htpos : 0 < t := by positivity
  set Kc : Set (Fin n → X → ℝ) := {ω | ¬ ∀ k x, ω k x ∈ Set.Icc a b} with hKcdef
  set Bad : Set (Fin n → X → ℝ) :=
    {ω | ∃ A : Finset (Fin n), n ≤ 2 * A.card ∧ ∃ p, psi s a b p A ω ≤ 1 / l * n} with hBaddef
  set Mk : Set (Fin n → X → ℝ) := {ω | t / 4 ≤ ∑ k, FF s a b β ν ε k ω} with hMkdef
  have hsub : {ω | (∑ k, al s β k ω) / n ≤ δ} ⊆ Kc ∪ (Bad ∪ Mk) := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨hK, hBad, hMk⟩ := hcon
    have hK' : ∀ k x, ω k x ∈ Set.Icc a b := by
      by_contra h; exact hK h
    set S := Finset.univ.filter (fun k => zq s β k ω ≤ ε) with hS
    have hScard : S.card ≤ n := by simpa using Finset.card_le_univ S
    by_cases hc : n ≤ 2 * S.card
    · have hpsi : ∀ p, t < psi s a b p S ω := by
        intro p
        by_contra h
        exact hBad ⟨S, hc, p, not_lt.mp h⟩
      have hsum : ∑ k ∈ S, gam s a b β k ω = ∑ p, gb s β ω p * psi s a b p S ω := by
        unfold gam psi
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      have hgt : t < ∑ k ∈ S, gam s a b β k ω := by
        rw [hsum]
        calc t = ∑ p, gb s β ω p * t := by rw [← Finset.sum_mul, gb_sum, one_mul]
          _ < _ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
              (fun p _ => mul_lt_mul_of_pos_left (hpsi p) (gb_pos s β ω p))
      have hFF : ∑ k, FF s a b β ν ε k ω = ∑ k ∈ S, |gam s a b β k ω - cc ν a b β| := by
        rw [hS, Finset.sum_filter]
        rfl
      apply hMk
      show t / 4 ≤ ∑ k, FF s a b β ν ε k ω
      rw [hFF]
      have h1 : ∑ k ∈ S, (gam s a b β k ω - cc ν a b β)
          ≤ ∑ k ∈ S, |gam s a b β k ω - cc ν a b β| :=
        Finset.sum_le_sum fun k _ => le_abs_self _
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (S.card : ℝ) * cc ν a b β ≤ n * (1 / l / 2) :=
        mul_le_mul (by exact_mod_cast hScard) hcc (cc_nonneg hL β) hnpos.le
      have h3 : (n : ℝ) * (1 / l / 2) = t / 2 := by rw [ht]; ring
      linarith
    · push Not at hc
      have hal : ∀ k ∈ Sᶜ, 2 * δ ≤ al s β k ω := by
        intro k hk
        have hk' : ε < zq s β k ω := by simpa [hS] using hk
        have h5 := al_ge_zq s a b β hβ k ω (hK' k)
        calc 2 * δ = exp (-(2 * (β * (b - a)))) * ε := by
              rw [hε]; linear_combination (-(2 * δ)) * hee
          _ ≤ exp (-(2 * (β * (b - a)))) * zq s β k ω := by gcongr
          _ ≤ _ := h5
      have hnn : ∀ k, 0 ≤ al s β k ω := fun k => Finset.sum_nonneg fun x _ => sq_nonneg _
      have h1 : (Sᶜ.card : ℝ) * (2 * δ) ≤ ∑ k, al s β k ω := by
        calc _ = ∑ k ∈ Sᶜ, 2 * δ := by simp
          _ ≤ ∑ k ∈ Sᶜ, al s β k ω := Finset.sum_le_sum hal
          _ ≤ ∑ k, al s β k ω :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hnn k)
      have h2 : (Sᶜ.card : ℝ) = n - S.card := by
        rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hScard]
      have h3 : (2 * S.card : ℝ) < n := by exact_mod_cast hc
      have h4 : (∑ k, al s β k ω) ≤ δ * n := by
        have := hω
        rw [Set.mem_ofPred_eq, div_le_iff₀ hnpos] at this
        exact this
      rw [h2] at h1
      nlinarith [mul_pos hδ (sub_pos.mpr h3)]
  have hKc : (envL ν X n).real Kc = 0 := by
    have := ae_env (X := X) (n := n) a b hL
    rw [ae_iff] at this
    rw [measureReal_def, hKcdef, this]
    simp
  have hBad : (envL ν X n).real Bad ≤ exp (-(n : ℝ)) := bad_bound s a b hL hM hcard hlpos hφ
  have hMkb : (envL ν X n).real Mk ≤ 8 * (b - a) * l * exp (2 * (β * (b - a))) * sqrt δ := by
    have hint : Integrable (fun ω => ∑ k, FF s a b β ν ε k ω) (envL ν X n) :=
      integrable_finsetSum _ fun k _ => FF_int s a b β hL ε k
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := envL ν X n)
      (f := fun ω => ∑ k, FF s a b β ν ε k ω)
      (Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun k _ => FF_nonneg s a b β ε k ω)
      hint (t / 4)
    rw [integral_finsetSum _ fun k _ => FF_int s a b β hL ε k] at hm
    have h5 : ∑ k : Fin n, ∫ ω, FF s a b β ν ε k ω ∂(envL ν X n)
        ≤ n * ((b - a) * exp (β * (b - a)) * sqrt ε) := by
      calc _ ≤ ∑ k : Fin n, (b - a) * exp (β * (b - a)) * sqrt ε :=
            Finset.sum_le_sum fun k _ => exp_FF s a b β hL hβ k hεpos.le
        _ = _ := by simp
    have e4 : exp (2 * (β * (b - a))) = exp (β * (b - a)) * exp (β * (b - a)) := by
      rw [← exp_add]; ring_nf
    have h6 : sqrt ε ≤ 2 * exp (β * (b - a)) * sqrt δ := by
      have : ε ≤ (2 * exp (β * (b - a))) ^ 2 * δ := by
        rw [hε, e4]
        nlinarith [exp_pos (β * (b - a)), mul_pos (exp_pos (β * (b - a))) (exp_pos (β * (b - a)))]
      calc sqrt ε ≤ sqrt ((2 * exp (β * (b - a))) ^ 2 * δ) := Real.sqrt_le_sqrt this
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h7 : t / 4 * (envL ν X n).real Mk
        ≤ n * ((b - a) * exp (β * (b - a)) * (2 * exp (β * (b - a)) * sqrt δ)) := by
      calc _ ≤ _ := hm
        _ ≤ _ := h5
        _ ≤ _ := by gcongr
    have h8 : (envL ν X n).real Mk * (t / 4)
        ≤ (8 * (b - a) * l * exp (2 * (β * (b - a))) * sqrt δ) * (t / 4) := by
      rw [e4]
      calc _ = t / 4 * (envL ν X n).real Mk := by ring
        _ ≤ _ := h7
        _ = _ := by rw [ht]; field_simp; ring
    exact le_of_mul_le_mul_right h8 (by positivity)
  calc _ ≤ (envL ν X n).real (Kc ∪ (Bad ∪ Mk)) :=
        measureReal_mono hsub (measure_ne_top (envL ν X n) _)
    _ ≤ (envL ν X n).real Kc + ((envL ν X n).real Bad + (envL ν X n).real Mk) :=
        (measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _)
    _ ≤ _ := by rw [hKc]; linarith

end Env3

end DP

namespace DP

open MeasureTheory Real OMA.S_arxiv_1806_04220_c2

theorem pos_abs_le {d n : ℕ} (p : LatticePath d n) (k : Fin n) (i : Fin d) : |pos p k i| ≤ n := by
  unfold pos
  rw [Finset.sum_apply]
  calc |∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), stepVec (p j) i|
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), |stepVec (p j) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), 1 := by
        apply Finset.sum_le_sum
        intro j _
        unfold stepVec
        split_ifs <;> simp
    _ = ((Finset.univ.filter (fun j : Fin n => j ≤ k)).card : ℤ) := by simp
    _ ≤ n := by
        have : (Finset.univ.filter (fun j : Fin n => j ≤ k)).card ≤ n := by
          simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin n => j ≤ k))
        exact_mod_cast this

theorem site_eq_iff {d n : ℕ} (p q : LatticePath d n) (k : Fin n) :
    site p k = site q k ↔ pos p k = pos q k := by
  constructor
  · intro h
    funext i
    have h1 := congrFun h i
    unfold site at h1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have hp := abs_le.mp (pos_abs_le p k i)
    have hq := abs_le.mp (pos_abs_le q k i)
    have : pos q k i - pos p k i = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h1
      rw [abs_lt]
      push_cast
      constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
    linarith
  · intro h
    unfold site
    rw [h]

theorem rho_eq {d n : ℕ} (μ : LatticePath d n → ℝ) :
    rho μ = (∑ k : Fin n, ∑ x : Box d n, (∑ p, if site p k = x then μ p else 0) ^ 2) / n := by
  unfold rho
  congr 1
  have hov : ∀ q q' : LatticePath d n,
      (overlap q q' : ℝ) = ∑ k : Fin n, if site q k = site q' k then (1 : ℝ) else 0 := by
    intro q q'
    unfold overlap
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [site_eq_iff]
  have key : ∀ k : Fin n, ∑ x : Box d n, (∑ p, if site p k = x then μ p else 0) ^ 2
      = ∑ q, ∑ q', μ q * μ q' * (if site q k = site q' k then (1 : ℝ) else 0) := by
    intro k
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.sum_eq_single (site q k)]
    · by_cases h : site q k = site q' k
      · simp [h]
      · simp [h, Ne.symm h]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  calc ∑ q, ∑ q', μ q * μ q' * (overlap q q' : ℝ)
      = ∑ q, ∑ q', ∑ k : Fin n, μ q * μ q' * (if site q k = site q' k then (1 : ℝ) else 0) := by
        simp only [hov, Finset.mul_sum]
    _ = ∑ q, ∑ k : Fin n, ∑ q', μ q * μ q' * (if site q k = site q' k then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = ∑ k : Fin n, ∑ q, ∑ q', μ q * μ q' * (if site q k = site q' k then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = _ := by simp only [key]

theorem rho_le_ell {d n : ℕ} (μ : LatticePath d n → ℝ) (h0 : ∀ p, 0 ≤ μ p) (h1 : ∑ p, μ p = 1) :
    rho μ ≤ ell μ := by
  have e : rho μ = ∑ q', μ q' * ellAt μ q' := by
    unfold rho ellAt
    have h : ∀ q' : LatticePath d n, μ q' * ((∑ q, μ q * (overlap q q' : ℝ)) / n)
        = (∑ q, μ q * μ q' * (overlap q q' : ℝ)) / n := by
      intro q'
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    simp only [h]
    rw [← Finset.sum_div, Finset.sum_comm]
  rw [e]
  calc ∑ q', μ q' * ellAt μ q' ≤ ∑ q', μ q' * ell μ := by
        apply Finset.sum_le_sum
        intro q' _
        apply mul_le_mul_of_nonneg_left _ (h0 q')
        exact le_ciSup (Set.finite_range _).bddAbove q'
    _ = ell μ := by rw [← Finset.sum_mul, h1, one_mul]

end DP

open MeasureTheory Real OMA.S_arxiv_1806_04220_c2 DP in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_04220_c2.main := by
  intro d hd ν a b hprob hab hsupp hmass hatom
  have hL : Law ν a b := ⟨hprob, hab, by rw [ae_iff]; exact hsupp⟩
  have hLpos : 0 < b - a := sub_pos.mpr hab
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hM : (1 : ℝ) ≤ 2 * d := by linarith
  obtain ⟨l, hlpos, hφ⟩ := phi_small hL hatom
    (show (0 : ℝ) < (1 / (2 * (2 * (d : ℝ)) * exp 2)) ^ 2 by positivity)
  set η := 1 / l / 4 with hη
  have hηpos : 0 < η := by positivity
  set m := ν.real (Set.Ioc (b - η / 2) b) with hm
  have hmpos : 0 < m := by
    rw [hm, Measure.real]
    exact ENNReal.toReal_pos (hmass (η / 2) (by positivity)).ne' (measure_ne_top _ _)
  set D := sqrt ((d : ℝ) ^ d) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hK1 : 1 ≤ 1 + D + 8 * (b - a) * l := by
    have : 0 ≤ 8 * (b - a) * l := by positivity
    linarith
  have hlog : 0 ≤ log (1 + D + 8 * (b - a) * l) := Real.log_nonneg hK1
  refine ⟨1 + 2 * (b - a) / (m * η ^ 2), 2 * (b - a) + log (1 + D + 8 * (b - a) * l),
    by positivity, by linarith, ?_⟩
  intro β hβ n hn δ hδ hδ1
  have hβ1 : 1 ≤ β := by
    have : 0 ≤ 2 * (b - a) / (m * η ^ 2) := by positivity
    linarith
  have hcc : cc ν a b β ≤ 1 / l / 2 := by
    have h1 := cc_small hL (β := β) (η := η) (by linarith) hηpos hmpos
    have h2 : 2 * (b - a) / (m * η * β) ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : 2 * (b - a) / (m * η ^ 2) ≤ β := by linarith
      rw [div_le_iff₀ (by positivity)] at h3
      calc 2 * (b - a) ≤ β * (m * η ^ 2) := h3
        _ = η * (m * η * β) := by ring
    calc cc ν a b β ≤ η + 2 * (b - a) / (m * η * β) := h1
      _ ≤ η + η := by linarith
      _ = 1 / l / 2 := by rw [hη]; ring
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty (LatticePath d n) := ⟨fun _ => (⟨0, hd⟩, true)⟩
  have henv : envLaw ν d n = envL ν (Box d n) n := rfl
  rw [henv]
  have hgibbs : ∀ ω : Env d n, gibbs β ω = gb site β ω := fun ω => rfl
  constructor
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    refine (rho_le_ell _ (fun p => ?_) ?_).trans hω
    · rw [hgibbs]; exact (gb_pos site β ω p).le
    · rw [hgibbs]; exact gb_sum site β ω
  · have hcard : (Fintype.card (LatticePath d n) : ℝ) ≤ (2 * (d : ℝ)) ^ n := by
      have : Fintype.card (LatticePath d n) = (d * 2) ^ n := by simp [LatticePath]
      rw [this]
      push_cast
      rw [mul_comm]
    have habs := absBound (X := Box d n) site a b β hL hM hcard hn hlpos hφ (by linarith) hcc hδ
    have hset : {ω : Env d n | rho (gibbs β ω) ≤ δ}
        = {ω | (∑ k, al site β k ω) / n ≤ δ} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [rho_eq]
      rfl
    rw [hset]
    by_cases hsmall : δ * (Fintype.card (Box d n) : ℝ) < 1
    · have hc : 0 < (Fintype.card (Box d n) : ℝ) := by exact_mod_cast Fintype.card_pos
      have hempty : {ω : Fin n → Box d n → ℝ | (∑ k, al site β k ω) / n ≤ δ} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [lt_div_iff₀ hnpos]
        have h1 : (n : ℝ) ≤ (Fintype.card (Box d n) : ℝ) * ∑ k, al site β k ω := by
          rw [Finset.mul_sum]
          calc (n : ℝ) = ∑ k : Fin n, (1 : ℝ) := by simp
            _ ≤ _ := Finset.sum_le_sum fun k _ => al_ge_card site β k ω
        by_contra h
        push Not at h
        have h2 := mul_le_mul_of_nonneg_left h hc.le
        nlinarith [mul_lt_mul_of_pos_right hsmall hnpos]
      rw [hempty]
      simp
      positivity
    · push Not at hsmall
      have hcardB : (Fintype.card (Box d n) : ℝ) = (2 * (n : ℝ) + 1) ^ d := by
        have : Fintype.card (Box d n) = (2 * n + 1) ^ d := by simp [Box, ZMod.card]
        rw [this]
        push_cast
        rfl
      rw [hcardB] at hsmall
      have hdpos : (0 : ℝ) < d := by linarith
      have h1 : ((2 * (n : ℝ) + 1) / d) ^ d ≤ exp (2 * n) := by
        have h2 : (2 * (n : ℝ) + 1) / d ≤ exp (2 * n / d) := by
          calc (2 * (n : ℝ) + 1) / d = 2 * n / d + 1 / d := by ring
            _ ≤ 2 * n / d + 1 := by
                have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hdpos]; exact hd1
                linarith
            _ ≤ exp (2 * n / d) := add_one_le_exp _
        calc _ ≤ exp (2 * n / d) ^ d := pow_le_pow_left₀ (by positivity) h2 d
          _ = exp (2 * n) := by
              rw [← exp_nat_mul]
              congr 1
              field_simp
      have h3 : exp (-(n : ℝ)) ^ 2 ≤ (d : ℝ) ^ d * δ := by
        have e : exp (-(n : ℝ)) ^ 2 = 1 / exp (2 * n) := by
          rw [← exp_nat_mul, one_div, ← exp_neg]
          congr 1
          push_cast
          ring
        rw [e, div_le_iff₀ (exp_pos _)]
        calc (1 : ℝ) ≤ δ * (2 * (n : ℝ) + 1) ^ d := hsmall
          _ = (d : ℝ) ^ d * δ * ((2 * (n : ℝ) + 1) / d) ^ d := by
              rw [div_pow]
              field_simp
          _ ≤ (d : ℝ) ^ d * δ * exp (2 * n) := by gcongr
      have h4 : exp (-(n : ℝ)) ≤ D * sqrt δ := by
        rw [hD, ← Real.sqrt_mul (by positivity)]
        exact Real.le_sqrt_of_sq_le h3
      have h5 : 1 ≤ exp (2 * (β * (b - a))) := one_le_exp (by positivity)
      have h6 : D * sqrt δ ≤ D * exp (2 * (β * (b - a))) * sqrt δ := by
        have h0 : 0 ≤ D * sqrt δ := by positivity
        nlinarith
      have h7 : (1 + D + 8 * (b - a) * l) * exp (2 * (β * (b - a)))
          ≤ exp ((2 * (b - a) + log (1 + D + 8 * (b - a) * l)) * β) := by
        have e7 : exp ((2 * (b - a) + log (1 + D + 8 * (b - a) * l)) * β)
            = exp (2 * (β * (b - a))) * exp (log (1 + D + 8 * (b - a) * l) * β) := by
          rw [← exp_add]; ring_nf
        rw [e7, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        calc 1 + D + 8 * (b - a) * l = exp (log (1 + D + 8 * (b - a) * l)) :=
              (exp_log (by linarith)).symm
          _ ≤ exp (log (1 + D + 8 * (b - a) * l) * β) :=
              exp_le_exp.mpr (le_mul_of_one_le_right hlog hβ1)
      have h8 : 0 ≤ exp (2 * (β * (b - a))) * sqrt δ := by positivity
      calc _ ≤ exp (-(n : ℝ)) + 8 * (b - a) * l * exp (2 * (β * (b - a))) * sqrt δ := habs
        _ ≤ D * exp (2 * (β * (b - a))) * sqrt δ
            + 8 * (b - a) * l * exp (2 * (β * (b - a))) * sqrt δ := by linarith
        _ ≤ (1 + D + 8 * (b - a) * l) * exp (2 * (β * (b - a))) * sqrt δ := by nlinarith
        _ ≤ _ := by gcongr
