import OMAStatements.S_mo_93897
import Mathlib

namespace OMA.W293

open Filter Set MeasureTheory Topology

theorem aux_lim (U : Ultrafilter ℕ) (a : ℕ → ℝ) (C : ℝ) (h : ∀ n, |a n| ≤ C) :
    Tendsto a (U : Filter ℕ) (𝓝 (limUnder (U : Filter ℕ) a)) := by
  apply tendsto_nhds_limUnder
  have hle : ((Ultrafilter.map a U) : Filter ℝ) ≤ 𝓟 (Icc (-C) C) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact Filter.mem_map.2 (Filter.Eventually.of_forall (fun n => abs_le.1 (h n)))
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ hle
  exact ⟨x, by rw [Ultrafilter.coe_map] at hx; exact hx⟩

theorem diff_bound {G : Type*} [MeasurableSpace G] (μ : Measure G) (f : G → ℝ) (C : ℝ)
    (hfm : Measurable f) (hC0 : 0 ≤ C) (hC : ∀ x, ‖f x‖ ≤ C) (S T : Set G) (hSm : MeasurableSet S)
    (hTm : MeasurableSet T) (hSf : μ S < ⊤) (hTf : μ T < ⊤) :
    ‖(∫ x in T, f x ∂μ) - ∫ x in S, f x ∂μ‖ ≤ 2 * C * μ.real (symmDiff T S) := by
  have hiS : IntegrableOn f S μ :=
    Measure.integrableOn_of_bounded hSf.ne hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  have hiT : IntegrableOn f T μ :=
    Measure.integrableOn_of_bounded hTf.ne hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  have e1 := integral_inter_add_sdiff hSm hiT
  have e2 := integral_inter_add_sdiff hTm hiS
  rw [inter_comm] at e2
  have hfin : μ (symmDiff T S) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (t := T ∪ S) ?_)
      (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.2 ⟨hTf, hSf⟩)))
    intro x hx
    rcases Set.mem_symmDiff.1 hx with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have h1 : ‖∫ x in T \ S, f x ∂μ‖ ≤ C * μ.real (symmDiff T S) := by
    refine (norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono sdiff_subset) hTf) (fun x _ => hC x)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono (fun x hx => Set.mem_symmDiff.2 (Or.inl hx)) hfin) hC0
  have h2 : ‖∫ x in S \ T, f x ∂μ‖ ≤ C * μ.real (symmDiff T S) := by
    refine (norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono sdiff_subset) hSf) (fun x _ => hC x)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono (fun x hx => Set.mem_symmDiff.2 (Or.inr hx)) hfin) hC0
  have : (∫ x in T, f x ∂μ) - ∫ x in S, f x ∂μ =
      (∫ x in T \ S, f x ∂μ) - ∫ x in S \ T, f x ∂μ := by
    rw [← e1, ← e2]; ring
  rw [this]
  calc _ ≤ ‖∫ x in T \ S, f x ∂μ‖ + ‖∫ x in S \ T, f x ∂μ‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

end OMA.W293


open Filter Set MeasureTheory Topology Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_93897.main := by
  intro G _ _ _ μ _ S hS hF
  suffices key : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∃ mean : (G → ℝ) → ℝ,
      mean 1 = 1 ∧
      (∀ f g : G → ℝ, OMA.S_mo_93897.boundedMeasurable f → OMA.S_mo_93897.boundedMeasurable g →
        mean (f + g) = mean f + mean g) ∧
      (∀ (c : ℝ) (f : G → ℝ), OMA.S_mo_93897.boundedMeasurable f → mean (c • f) = c * mean f) ∧
      (∀ f : G → ℝ, OMA.S_mo_93897.boundedMeasurable f → (∀ x, 0 ≤ f x) → 0 ≤ mean f) ∧
      (∀ (g : G) (f : G → ℝ), OMA.S_mo_93897.boundedMeasurable f →
        mean (fun x => f (g * x)) = mean f) ∧
      (∀ f g : G → ℝ, OMA.S_mo_93897.boundedMeasurable f → OMA.S_mo_93897.boundedMeasurable g →
        f =ᵐ[μ] g → mean f = mean g) from key _ Nat.hyperfilter_le_atTop
  intro U hU
  have hpos : ∀ n, 0 < μ.real (S n) := fun n =>
    ENNReal.toReal_pos (hS n).2.1.ne' (hS n).2.2.ne
  let A : (G → ℝ) → ℕ → ℝ := fun f n => (∫ x in S n, f x ∂μ) / μ.real (S n)
  have hbd : ∀ f : G → ℝ, OMA.S_mo_93897.boundedMeasurable f →
      ∃ C, 0 ≤ C ∧ (∀ x, ‖f x‖ ≤ C) ∧ ∀ n, |A f n| ≤ C := by
    rintro f ⟨hfm, C, hC⟩
    refine ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _), fun n => ?_⟩
    have h1 := norm_setIntegral_le_of_norm_le_const (hS n).2.2
      (fun x (_ : x ∈ S n) => (hC x).trans (le_max_left C 0)) (μ := μ)
    rw [Real.norm_eq_abs] at h1
    show |(∫ x in S n, f x ∂μ) / μ.real (S n)| ≤ max C 0
    rw [abs_div, abs_of_pos (hpos n), div_le_iff₀ (hpos n)]
    exact h1
  have hlim : ∀ f : G → ℝ, OMA.S_mo_93897.boundedMeasurable f →
      Tendsto (A f) (U : Filter ℕ) (𝓝 (limUnder (U : Filter ℕ) (A f))) := by
    intro f hf
    obtain ⟨C, -, -, hC⟩ := hbd f hf
    exact OMA.W293.aux_lim U (A f) C hC
  have hint : ∀ f : G → ℝ, OMA.S_mo_93897.boundedMeasurable f → ∀ n, IntegrableOn f (S n) μ := by
    rintro f ⟨hfm, C, hC⟩ n
    exact Measure.integrableOn_of_bounded (hS n).2.2.ne hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  refine ⟨fun f => limUnder (U : Filter ℕ) (A f), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : A 1 = fun _ => 1 := by
      funext n
      show (∫ x in S n, (1 : G → ℝ) x ∂μ) / μ.real (S n) = 1
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
      exact div_self (hpos n).ne'
    show limUnder (U : Filter ℕ) (A 1) = 1
    rw [h1]
    exact tendsto_const_nhds.limUnder_eq
  · intro f g hf hg
    have h1 : A (f + g) = A f + A g := by
      funext n
      show (∫ x in S n, (f + g) x ∂μ) / μ.real (S n) = _
      simp only [Pi.add_apply]
      rw [integral_add (hint f hf n) (hint g hg n), add_div]
    show limUnder (U : Filter ℕ) (A (f + g)) = _
    rw [h1]
    exact ((hlim f hf).add (hlim g hg)).limUnder_eq
  · intro c f hf
    have h1 : A (c • f) = fun n => c * A f n := by
      funext n
      show (∫ x in S n, (c • f) x ∂μ) / μ.real (S n) = c * ((∫ x in S n, f x ∂μ) / μ.real (S n))
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, mul_div_assoc]
    show limUnder (U : Filter ℕ) (A (c • f)) = _
    rw [h1]
    exact ((hlim f hf).const_mul c).limUnder_eq
  · intro f hf h0
    refine ge_of_tendsto' (hlim f hf) (fun n => ?_)
    exact div_nonneg (setIntegral_nonneg (hS n).1 (fun x _ => h0 x)) (hpos n).le
  · intro g f hf
    have hfm := hf.1
    obtain ⟨C, hC0, hC, -⟩ := hbd f hf
    have hfg : OMA.S_mo_93897.boundedMeasurable (fun x => f (g * x)) :=
      ⟨hfm.comp (measurable_const_mul g), ⟨C, fun x => hC _⟩⟩
    have hdiff : Tendsto (fun n => A (fun x => f (g * x)) n - A f n) atTop (𝓝 0) := by
      have ht := (hF g).const_mul (2 * C)
      rw [mul_zero] at ht
      refine squeeze_zero_norm (fun n => ?_) ht
      have hTm : MeasurableSet (g • S n) := (hS n).1.const_smul g
      have hTf : μ (g • S n) < ⊤ := by rw [measure_smul]; exact (hS n).2.2
      have e : ∫ x in S n, f (g * x) ∂μ = ∫ y in g • S n, f y ∂μ := by
        have hpre : (fun x => g * x) ⁻¹' (g • S n) = S n := by
          ext x; exact Set.smul_mem_smul_set_iff
        rw [← (measurePreserving_mul_left μ g).setIntegral_preimage_emb
          (measurableEmbedding_mulLeft g) f (g • S n), hpre]
      have hb := OMA.W293.diff_bound μ f C hfm hC0 hC (S n) (g • S n) (hS n).1 hTm (hS n).2.2 hTf
      show ‖(∫ x in S n, f (g * x) ∂μ) / μ.real (S n) - (∫ x in S n, f x ∂μ) / μ.real (S n)‖ ≤
        2 * C * (μ.real (symmDiff (g • S n) (S n)) / μ.real (S n))
      rw [e, ← sub_div, norm_div, Real.norm_eq_abs (μ.real (S n)), abs_of_pos (hpos n),
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hb (hpos n).le
    have h2 : Tendsto (A (fun x => f (g * x))) (U : Filter ℕ) (𝓝 (0 + limUnder (U : Filter ℕ) (A f))) := by
      have := ((hdiff.mono_left hU).add (hlim f ⟨hfm, C, hC⟩))
      refine this.congr (fun n => ?_)
      simp
    rw [zero_add] at h2
    exact h2.limUnder_eq
  · intro f g hf hg hfg
    have h1 : A f = A g := by
      funext n
      show (∫ x in S n, f x ∂μ) / μ.real (S n) = (∫ x in S n, g x ∂μ) / μ.real (S n)
      rw [integral_congr_ae (ae_restrict_of_ae hfg)]
    show limUnder (U : Filter ℕ) (A f) = limUnder (U : Filter ℕ) (A g)
    rw [h1]

