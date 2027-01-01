import OMAStatements.S_arxiv_2605_06962_c2
import Mathlib

namespace W21_2605_06962

open OMA.S_arxiv_2605_06962_c2 Filter MeasureTheory Set
open scoped Topology

noncomputable local instance : MeasurableSpace (AddCircle (1 : ℝ)) :=
  (AddCircle.measureSpace (1 : ℝ)).toMeasurableSpace

lemma re_le_one (y : AddCircle (1 : ℝ)) : ((AddCircle.toCircle y : ℂ)).re ≤ 1 := by
  have := Complex.re_le_norm (AddCircle.toCircle y : ℂ)
  rwa [Circle.norm_coe] at this

lemma eq_zero_of_re_eq_one (y : AddCircle (1 : ℝ)) (h : ((AddCircle.toCircle y : ℂ)).re = 1) :
    y = 0 := by
  have hn := Circle.norm_coe (AddCircle.toCircle y)
  have hsq : ‖(AddCircle.toCircle y : ℂ)‖ ^ 2 = (AddCircle.toCircle y : ℂ).re ^ 2 +
      (AddCircle.toCircle y : ℂ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hn, h] at hsq
  have him : (AddCircle.toCircle y : ℂ).im = 0 := by nlinarith
  have h1 : AddCircle.toCircle y = 1 := by
    apply Subtype.ext
    apply Complex.ext
    · simpa using h
    · simpa using him
  apply AddCircle.injective_toCircle (one_ne_zero)
  rw [h1, AddCircle.toCircle_zero]

lemma obs_eq (n : ℕ) (a : ℕ → ℝ) (x : AddCircle (1 : ℝ)) :
    observable n a 0 x = ∑ k ∈ (Finset.Icc 1 n).filter Odd,
      a k * ((AddCircle.toCircle (k • x) : ℂ)).re := by
  unfold observable; simp

lemma obs_zero (n : ℕ) (a : ℕ → ℝ) :
    observable n a 0 0 = ∑ k ∈ (Finset.Icc 1 n).filter Odd, a k := by
  rw [obs_eq]; simp

lemma obs_le (n : ℕ) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (x : AddCircle (1 : ℝ)) :
    observable n a 0 x ≤ observable n a 0 0 := by
  rw [obs_eq, obs_zero]
  refine Finset.sum_le_sum fun k _ => ?_
  have := re_le_one (k • x)
  nlinarith [ha k]

lemma obs_eq_zero (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ) (h1 : 0 < a 1) (ha : ∀ k, 0 ≤ a k)
    (x : AddCircle (1 : ℝ)) (hx : observable n a 0 x = observable n a 0 0) : x = 0 := by
  rw [obs_eq, obs_zero] at hx
  have hmem : 1 ∈ (Finset.Icc 1 n).filter Odd := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨le_rfl, hn⟩, odd_one⟩
  have hz : ∑ k ∈ (Finset.Icc 1 n).filter Odd, a k * (1 - ((AddCircle.toCircle (k • x) : ℂ)).re)
      = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; linarith
  have hnn : ∀ k ∈ (Finset.Icc 1 n).filter Odd,
      0 ≤ a k * (1 - ((AddCircle.toCircle (k • x) : ℂ)).re) := fun k _ =>
    mul_nonneg (ha k) (by linarith [re_le_one (k • x)])
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz 1 hmem
  have hre : ((AddCircle.toCircle ((1 : ℕ) • x) : ℂ)).re = 1 := by
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  rw [one_smul] at hre
  exact eq_zero_of_re_eq_one x hre

lemma obs_cont (n : ℕ) (a : ℕ → ℝ) : Continuous (observable n a 0) := by
  have : observable n a 0 = fun x => ∑ k ∈ (Finset.Icc 1 n).filter Odd,
      a k * ((AddCircle.toCircle (k • x) : ℂ)).re := funext (obs_eq n a)
  rw [this]
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  exact Complex.continuous_re.comp (continuous_subtype_val.comp
    (AddCircle.continuous_toCircle.comp (continuous_id.nsmul k)))

lemma doubling_meas : Measurable doubling :=
  (continuous_id.zsmul (2 : ℤ)).measurable

lemma doubling_zero : doubling 0 = 0 := by simp [doubling]

lemma dirac_inv : InvariantProbability (Measure.dirac (0 : AddCircle (1 : ℝ))) := by
  refine ⟨inferInstance, doubling_meas, ?_⟩
  have := Measure.map_dirac' doubling_meas (0 : AddCircle (1 : ℝ))
  rw [doubling_zero] at this
  exact this

lemma integrable_obs (n : ℕ) (a : ℕ → ℝ) (μ : Measure (AddCircle (1 : ℝ)))
    [IsProbabilityMeasure μ] : Integrable (observable n a 0) μ :=
  (obs_cont n a).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

/-- Half-circle selector `x ↦ x/2` on `[0, 1)`. -/
noncomputable def sel (x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  (((AddCircle.equivIco 1 0 x : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))

lemma sel_coe (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : sel (t : AddCircle (1 : ℝ)) = ((t / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  unfold sel
  rw [AddCircle.equivIco_coe_eq (by simpa using ht)]

lemma half_ne_zero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  rw [zsmul_eq_mul, mul_one] at hm
  have hlo : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
  have hhi : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < (1 : ℝ) by linarith)
  omega

lemma sel_double (x : AddCircle (1 : ℝ)) : doubling (sel x) = x := by
  unfold sel doubling
  rw [← AddCircle.coe_zsmul]
  have : ((2 : ℤ) • ((AddCircle.equivIco 1 0 x : ℝ) / 2) : ℝ) = (AddCircle.equivIco 1 0 x : ℝ) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [this]
  exact (AddCircle.equivIco 1 0).symm_apply_apply x

lemma sel_cont (x : AddCircle (1 : ℝ)) (hx : x ≠ 0) : ContinuousAt sel x := by
  unfold sel
  have h := AddCircle.continuousAt_equivIco (p := (1 : ℝ)) (a := 0) hx
  exact (AddCircle.continuous_mk' 1).continuousAt.comp
    (((continuous_subtype_val.continuousAt).comp h).div_const 2)

lemma sel_jump : JumpAt sel 0 := by
  refine ⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)), 0, half_ne_zero, ?_, ?_, Or.inr ?_⟩
  · have hc : Tendsto (fun t : ℝ => (((t + 1) / 2 : ℝ) : AddCircle (1 : ℝ))) (𝓝[<] (0 : ℝ))
        (𝓝 ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) := by
      have : Continuous (fun t : ℝ => (((t + 1) / 2 : ℝ) : AddCircle (1 : ℝ))) :=
        (AddCircle.continuous_mk' 1).comp ((continuous_id.add continuous_const).div_const 2)
      have h2 := this.tendsto 0
      simp only [zero_add] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    have hI : Ioo (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hI] with t ht
    rw [zero_add]
    have e : ((t : ℝ) : AddCircle (1 : ℝ)) = ((t + 1 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [e, sel_coe _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  · have hc : Tendsto (fun t : ℝ => ((t / 2 : ℝ) : AddCircle (1 : ℝ))) (𝓝[>] (0 : ℝ))
        (𝓝 (0 : AddCircle (1 : ℝ))) := by
      have : Continuous (fun t : ℝ => ((t / 2 : ℝ) : AddCircle (1 : ℝ))) :=
        (AddCircle.continuous_mk' 1).comp (continuous_id.div_const 2)
      have h2 := this.tendsto 0
      simp only [zero_div, AddCircle.coe_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hI] with t ht
    rw [zero_add, sel_coe _ ⟨ht.1.le, ht.2⟩]
  · have := sel_coe 0 ⟨le_rfl, by norm_num⟩
    simpa using this

lemma flower_one : Flower 1 (closure (range sel)) :=
  ⟨sel, {0}, by simp, sel_double, fun x hx => by
    rw [Finset.mem_singleton] at hx; subst hx; exact sel_jump,
    fun x hx => sel_cont x (by simpa using hx), rfl⟩

lemma flower_mono {m n : ℕ} (h : m ≤ n) {F : Set (AddCircle (1 : ℝ))} (hF : Flower m F) :
    Flower n F := by
  obtain ⟨η, J, hJ, h1, h2, h3, h4⟩ := hF
  exact ⟨η, J, hJ.trans h, h1, h2, h3, h4⟩

lemma zero_mem_flower : (0 : AddCircle (1 : ℝ)) ∈ closure (range sel) := by
  apply subset_closure
  refine ⟨0, ?_⟩
  have := sel_coe 0 ⟨le_rfl, by norm_num⟩
  simpa using this

end W21_2605_06962

open OMA.S_arxiv_2605_06962_c2 Filter MeasureTheory Set W21_2605_06962 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06962_c2.main := by
  intro n hn _ a h1 ha
  have hmaxδ : Maximizes (observable n a 0) (Measure.dirac 0) := by
    intro ν ⟨hν, _⟩
    rw [integral_dirac]
    calc (∫ x, observable n a 0 x ∂ν) ≤ ∫ _x, observable n a 0 0 ∂ν :=
          integral_mono (integrable_obs n a ν) (integrable_const _) (obs_le n a ha)
      _ = observable n a 0 0 := by simp
  refine ⟨⟨dirac_inv, hmaxδ⟩, fun μ ⟨hμ, hμinv⟩ hmax => ?_⟩
  have hge := hmax _ dirac_inv
  rw [integral_dirac] at hge
  have hle : (∫ x, observable n a 0 x ∂μ) ≤ observable n a 0 0 := by
    calc (∫ x, observable n a 0 x ∂μ) ≤ ∫ _x, observable n a 0 0 ∂μ :=
          integral_mono (integrable_obs n a μ) (integrable_const _) (obs_le n a ha)
      _ = observable n a 0 0 := by simp
  have hint : ∫ x, (observable n a 0 0 - observable n a 0 x) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) (integrable_obs n a μ)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.2 (obs_le n a ha x))
    ((integrable_const _).sub (integrable_obs n a μ))).1 hint
  have hsing : ({0} : Set (AddCircle (1 : ℝ))) ∈ ae μ := by
    filter_upwards [hae] with x hx
    exact obs_eq_zero n hn a h1 ha x (by simp at hx; linarith)
  have hsupp : μ.support ⊆ {0} := Measure.support_subset_of_isClosed isClosed_singleton hsing
  refine ⟨hsupp, closure (range sel), flower_one, flower_mono hn flower_one, ?_⟩
  exact hsupp.trans (singleton_subset_iff.2 zero_mem_flower)
