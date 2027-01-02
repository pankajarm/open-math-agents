import OMAStatements.S_mo_211585_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_211585_c2 MeasureTheory FourierTransform Filter Finset
variable {n : ℕ}

private lemma extension_pos (μ : Measure (Space (n+1))) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (T : Set (Space n)) (ht : IsCompact T) (hp : 0 < volume T) :
    0 < energy μ T := by
  have c : Continuous (Function.uncurry (@wave n)) := by
    unfold Function.uncurry wave
    fun_prop
  have h : Continuous (fun x : Space (n+1) => ‖∫ u in T, wave x u‖ ^ 2) :=
    (continuous_parametric_integral_of_continuous c ht).norm.pow 2
  apply integral_pos_of_integrable_nonneg_nonzero (x := 0) h
  · refine Integrable.of_bound h.aestronglyMeasurable ((volume.real T)^2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have w : ∀ u ∈ T, ‖wave x u‖ ≤ 1 :=
      fun u _ => (Complex.norm_exp_ofReal_mul_I _).le
    simpa using norm_setIntegral_le_of_norm_le_const ht.measure_lt_top w
  · exact fun _ => sq_nonneg _
  · have w : (fun u : Space n => wave 0 u) = fun _ => (1 : ℂ) := by
      funext u
      simp [wave]
    have he : 0 < volume.real T := ENNReal.toReal_pos hp.ne' ht.measure_lt_top.ne
    simp only [w, setIntegral_const, Complex.real_smul, mul_one]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr he.ne'))

private lemma freq_energy (f : Signal n) :
    ‖f‖^2 = ∫ ξ, ‖𝓕 f ξ‖^2 := by
  rw [← Lp.norm_fourier_eq f, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private lemma freq_int (f : Signal n) :
    Integrable (fun ξ => ‖𝓕 f ξ‖^2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp (𝓕 f)).1).mp (Lp.memLp (𝓕 f))

private lemma cap_meas (δ : ℝ) (c : Space n) : MeasurableSet (cap δ c) := by
  have hc : IsClosed (cap δ c) := by
    unfold cap
    rw [Set.ofPred_and, Set.ofPred_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
  exact hc.measurableSet

set_option maxHeartbeats 1100000 in
theorem OMA.solution : type_of% @OMA.S_mo_211585_c2.main := by
  intro d k δ c μ _ _ K T J ht hp hJ hK ht'
  have he := extension_pos μ T ht hp
  have test := hK T ht ht'
  have s : (∑ i, energy μ (T ∩ cube δ (c i))) = (J.card : ℝ) * energy μ T := by
    have hz : energy μ (∅ : Set (Space d)) = 0 := by simp [energy]
    calc
      _ = ∑ i : Fin k, (if i ∈ J then energy μ T else 0) := by
        refine sum_congr rfl fun i _ => ?_
        rw [hJ i]
        split_ifs <;> simp [hz]
      _ = _ := by simp
  rw [s] at test
  have hk : 1 ≤ (J.card : ℝ) * K^2 := by
    apply le_of_mul_le_mul_right _ he
    linarith only [test]
  refine ⟨hk, ?_⟩
  intro f hs
  constructor
  · have piece (i : Fin k) : ∃ g : Signal d, restricts f g (cap δ (c i)) := by
      have h : MemLp ((cap δ (c i)).indicator (fun η => 𝓕 f η)) 2 volume :=
        MemLp.indicator (cap_meas δ (c i)) (Lp.memLp (𝓕 f))
      refine ⟨𝓕⁻ (h.toLp _ : Signal d), ?_⟩
      unfold restricts
      rw [fourier_fourierInv_eq]
      exact h.coeFn_toLp
    choose g hg using piece
    exact ⟨g, hg⟩
  · intro g hg
    have all_eq : ∀ᵐ ξ ∂volume, ∀ i, 𝓕 (g i) ξ =
        (cap δ (c i)).indicator (fun η => 𝓕 f η) ξ := eventually_all.mpr hg
    have pl : ‖f‖^2 ≤ ∑ i, ‖g i‖^2 := by
      simp_rw [freq_energy]
      rw [← integral_finsetSum _ (fun i _ => freq_int (g i))]
      apply integral_mono_ae (freq_int f) (integrable_finsetSum _ fun i _ => freq_int (g i))
      filter_upwards [hs, all_eq] with ξ hx h
      by_cases hf : 𝓕 f ξ = 0
      · rw [hf, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact sum_nonneg fun _ _ => sq_nonneg _
      · obtain ⟨i, hi⟩ := hx hf
        have u := single_le_sum (f := fun j => ‖𝓕 (g j) ξ‖^2)
          (fun j _ => sq_nonneg _) (mem_univ i)
        exact le_trans (by rw [h i, Set.indicator_of_mem hi]) u
    exact pl.trans (le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) hk)
