import OMAStatements.S_mo_101917_c2
import Mathlib

namespace OMA.S_mo_101917_c2

open MeasureTheory Filter


theorem inv_ae (g : ℝ → ℝ) (hg : StrictMono g) (hc : Continuous g) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (h : MeasurePreserving g μ μ) : ∀ᵐ x ∂μ, g x = x := by
  have pre : ∀ c, μ (Set.Iio (g c)) = μ (Set.Iio c) := fun c => by
    rw [← h.measure_preimage measurableSet_Iio.nullMeasurableSet]
    congr 1; ext x; simp [hg.lt_iff_lt]
  have n1 : ∀ c, μ (Set.Ico c (g c)) = 0 := fun c => by
    rcases le_total c (g c) with hcg | hcg
    · rw [show Set.Ico c (g c) = Set.Iio (g c) \ Set.Iio c by ext; simp, measure_sdiff (Set.Iio_subset_Iio hcg)
        measurableSet_Iio.nullMeasurableSet (measure_ne_top _ _), pre, tsub_self]
    · rw [Set.Ico_eq_empty (not_lt.2 hcg)]; simp
  have n2 : ∀ c, μ (Set.Ico (g c) c) = 0 := fun c => by
    rcases le_total (g c) c with hcg | hcg
    · rw [show Set.Ico (g c) c = Set.Iio c \ Set.Iio (g c) by ext; simp, measure_sdiff (Set.Iio_subset_Iio hcg)
        measurableSet_Iio.nullMeasurableSet (measure_ne_top _ _), pre, tsub_self]
    · rw [Set.Ico_eq_empty (not_lt.2 hcg)]; simp
  have hnull : μ (⋃ q : ℚ, (Set.Ico (q : ℝ) (g q) ∪ Set.Ico (g q) (q : ℝ))) = 0 := by
    rw [measure_iUnion_null_iff]
    intro q; exact measure_union_null (n1 _) (n2 _)
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro x hx
  rw [Set.mem_iUnion]
  rcases lt_or_gt_of_ne (show g x ≠ x from hx) with hlt | hlt
  · have hU : {y | g y < x} ∈ nhds x := (isOpen_lt hc continuous_const).mem_nhds hlt
    obtain ⟨b, hb, hb'⟩ := exists_Ico_subset_of_mem_nhds hU ⟨x + 1, by linarith⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hb
    exact ⟨q, Or.inr ⟨le_of_lt (hb' ⟨hq1.le, hq2⟩), hq1⟩⟩
  · have hU : {y | x < g y} ∈ nhds x := (isOpen_lt continuous_const hc).mem_nhds hlt
    obtain ⟨b, hb, hb'⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨x - 1, by linarith⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hb
    exact ⟨q, Or.inl ⟨hq2.le, hb' ⟨hq1, hq2.le⟩⟩⟩

theorem sq_ae (f : ℝ ≃ₜ ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, f (f x) = x := by
  refine inv_ae (fun x => f (f x)) ?_ (by fun_prop) μ (h.comp h)
  rcases f.continuous.strictMono_of_inj f.injective with hm | hm
  · exact hm.comp hm
  · exact hm.comp hm

theorem nml_le (x : ℝ) (h0 : 0 ≤ x) : Real.negMulLog x ≤ 1 := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  · have := Real.one_sub_inv_le_log_of_pos hx
    have h2 := mul_le_mul_of_nonneg_left this h0
    rw [mul_sub, mul_inv_cancel₀ hx.ne'] at h2
    rw [Real.negMulLog]; linarith

def alt {k : ℕ} (N : ℕ) (p : Fin k × Fin k) : Fin N → Fin k :=
  fun i => if (i : ℕ) % 2 = 0 then p.1 else p.2

theorem word_alt {k : ℕ} (f : ℝ → ℝ) (c : ℝ → Fin k) (N : ℕ) (x : ℝ) (hx : f (f x) = x) :
    word f c N x = alt N (c x, c (f x)) := by
  have h2 : f^[2] x = x := hx
  have hper : ∀ m, f^[2 * m] x = x := fun m => by
    rw [Function.iterate_mul]; exact Function.iterate_fixed h2 m
  funext i
  unfold word alt
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · rw [if_pos hi]
    have : (i : ℕ) = 2 * (i / 2) := by omega
    rw [this, hper]
  · rw [if_neg (by omega)]
    have : (i : ℕ) = (2 * (i / 2)) + 1 := by omega
    rw [this, Function.iterate_succ_apply', hper]

theorem ent_bd {k : ℕ} (f : ℝ → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, f (f x) = x) (c : ℝ → Fin k) (N : ℕ) :
    0 ≤ wordEntropy μ f c N ∧ wordEntropy μ f c N ≤ (k * k : ℕ) := by
  classical
  constructor
  · exact Finset.sum_nonneg fun w _ => Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one
  · unfold wordEntropy
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (alt N)))]
    · refine (Finset.sum_le_card_nsmul _ _ 1 fun w _ => nml_le _ measureReal_nonneg).trans ?_
      rw [nsmul_eq_mul, mul_one, Nat.cast_le]
      refine Finset.card_image_le.trans ?_
      simp
    · intro w _ hw
      have : μ {x | word f c N x = w} = 0 := by
        refine measure_mono_null (t := {x | ¬ f (f x) = x}) (fun x hx hfx => hw ?_) (ae_iff.1 h)
        rw [Finset.mem_image]
        exact ⟨_, Finset.mem_univ _, (word_alt f c N x hfx).symm.trans hx⟩
      simp [measureReal_def, this]

theorem ls {k : ℕ} (f : ℝ → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, f (f x) = x) (c : ℝ → Fin k) :
    limsup (fun N : ℕ => ((wordEntropy μ f c N / N : ℝ) : EReal)) atTop = 0 := by
  apply Tendsto.limsup_eq
  have : Tendsto (fun N : ℕ => wordEntropy μ f c N / N) atTop (nhds 0) := by
    refine squeeze_zero (fun N => div_nonneg (ent_bd f μ h c N).1 (Nat.cast_nonneg _))
      (fun N => div_le_div_of_nonneg_right (ent_bd f μ h c N).2 (Nat.cast_nonneg _)) ?_
    exact tendsto_const_div_atTop_nhds_zero_nat _
  exact_mod_cast (continuous_coe_real_ereal.tendsto 0).comp this

theorem ks (f : ℝ → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, f (f x) = x) : ksEntropy μ f = 0 := by
  unfold ksEntropy
  apply le_antisymm
  · exact iSup_le fun k => iSup_le fun c => iSup_le fun _ => (ls f μ h c).le
  · refine le_trans (ls f μ h (fun _ => (0 : Fin 1))).ge ?_
    exact le_iSup_of_le 1 (le_iSup_of_le _ (le_iSup_of_le measurable_const le_rfl))

theorem lyap (f : ℝ → ℝ) (hf : ∀ x, f x = 2 * x) (x : ℝ) : lyapunov f x = (Real.log 2 : ℝ) := by
  have it : ∀ n : ℕ, f^[n] = fun y => 2 ^ n * y := fun n => by
    induction n with
    | zero => funext y; simp
    | succ n ih => funext y; rw [Function.iterate_succ_apply', ih, hf]; ring
  apply Tendsto.limsup_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : deriv f^[n] x = 2 ^ n := by rw [it]; simp
  rw [this, abs_of_pos (by positivity), Real.log_pow]
  have : (n : ℝ) ≠ 0 := by positivity
  congr 1; field_simp

theorem sol : type_of% @OMA.S_mo_101917_c2.main := by
  constructor
  · intro f μ _ h
    have h1 := sq_ae f μ h
    exact ⟨h1, ks f μ h1, fun _ _ => by rw [ks f μ h1]; exact EReal.coe_ennreal_nonneg _⟩
  · let f := Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero
    have hp : MeasurePreserving f (Measure.dirac 0) (Measure.dirac 0) :=
      ⟨f.continuous.measurable, by rw [Measure.map_dirac' f.continuous.measurable]; simp [f]⟩
    refine ⟨f, Measure.dirac 0, fun _ => rfl, rfl, hp, ks f _ (sq_ae f _ hp), ?_⟩
    simp_rw [lyap f (fun _ => rfl)]
    simp

end OMA.S_mo_101917_c2

theorem OMA.solution : type_of% @OMA.S_mo_101917_c2.main := OMA.S_mo_101917_c2.sol
