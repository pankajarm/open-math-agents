import OMAStatements.S_mo_342988

namespace OMA.P_mo_342988

open OMA.S_mo_342988 MeasureTheory ProbabilityTheory
open scoped ENNReal

lemma sqDist_nonneg {n : ℕ} (a b : Vec n) : 0 ≤ sqDist a b :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqDist_self {n : ℕ} (a : Vec n) : sqDist a a = 0 := by
  simp [sqDist]

lemma measurable_sqDist {n : ℕ} : Measurable (fun p : Vec n × Vec n => sqDist p.1 p.2) := by
  unfold sqDist
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (((measurable_pi_apply i).comp measurable_fst).sub
    ((measurable_pi_apply i).comp measurable_snd)).pow_const 2

lemma sq_integrable_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Ω → ℝ} (hu : MemLp u 2 μ) : Integrable (fun ω => (u ω) ^ 2) μ := by
  have h : (fun ω => (u ω) ^ 2) = u * u := funext fun ω => sq (u ω)
  rw [h]
  exact hu.integrable_mul hu

lemma lintegral_sqDist_eps_lt_top {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {ε : Ω → Vec n} (hsecond : ∀ i, MemLp (fun ω => ε ω i) 2 μ) :
    (∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) < ⊤ := by
  have hint : Integrable (fun ω => sqDist (ε ω) 0) μ := by
    unfold sqDist
    refine integrable_finsetSum _ fun i _ => ?_
    simpa using sq_integrable_of_memLp_two (hsecond i)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω => sqDist_nonneg _ _)]
  exact ENNReal.ofReal_lt_top

lemma solution_aux : type_of% @OMA.S_mo_342988.main := by
  intro Ω _ m n μ _ X ε hX hε hindep hsecond hcenter f hf
  have hmap : Measurable (fun ω => (X ω, f (X ω) + ε ω)) :=
    hX.prodMk ((hf.comp hX).add hε)
  refine ⟨Measure.isProbabilityMeasure_map hmap.aemeasurable, fun g hg => ?_⟩
  have hrisk_eq : modelRisk (modelLaw μ X ε f) g =
      ∫⁻ ω, ENNReal.ofReal (sqDist (g (X ω)) (f (X ω) + ε ω)) ∂μ := by
    unfold modelRisk modelLaw
    have hmeas_int : Measurable (fun z : Vec m × Vec n => ENNReal.ofReal (sqDist (g z.1) z.2)) :=
      ENNReal.measurable_ofReal.comp
        (OMA.P_mo_342988.measurable_sqDist.comp ((hg.comp measurable_fst).prodMk measurable_snd))
    exact lintegral_map hmeas_int hmap
  have hdecomp : ∀ (g' : Vec m → Vec n), Measurable g' →
      (∫⁻ ω, ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω) + ε ω)) ∂μ) =
        (∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) +
        (∫⁻ ω, ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω))) ∂μ) := by
    intro g' hg'
    let h : Ω → Vec n := fun ω => g' (X ω) - f (X ω)
    have hh_meas : Measurable h := (hg'.comp hX).sub (hf.comp hX)
    by_cases hfin : (∫⁻ ω, ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω))) ∂μ) = ⊤
    · rw [hfin, add_top]
      have hpoint : ∀ ω, ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω))) ≤
          2 * ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω) + ε ω)) +
          2 * ENNReal.ofReal (sqDist (ε ω) 0) := by
        intro ω
        have hreal : sqDist (g' (X ω)) (f (X ω)) ≤
            2 * sqDist (g' (X ω)) (f (X ω) + ε ω) + 2 * sqDist (ε ω) 0 := by
          unfold sqDist
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [Pi.add_apply, Pi.zero_apply, sub_zero]
          nlinarith [sq_nonneg ((g' (X ω) i - f (X ω) i) - 2 * ε ω i)]
        calc
          ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω)))
              ≤ ENNReal.ofReal (2 * sqDist (g' (X ω)) (f (X ω) + ε ω) + 2 * sqDist (ε ω) 0) :=
            ENNReal.ofReal_le_ofReal hreal
          _ = 2 * ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω) + ε ω)) +
              2 * ENNReal.ofReal (sqDist (ε ω) 0) := by
            rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (OMA.P_mo_342988.sqDist_nonneg _ _))
              (mul_nonneg zero_le_two (OMA.P_mo_342988.sqDist_nonneg _ _)),
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two]
            simp
      have hle_top : ⊤ ≤
          2 * (∫⁻ ω, ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω) + ε ω)) ∂μ) +
          2 * (∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) := by
        calc
          ⊤ = ∫⁻ ω, ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω))) ∂μ := hfin.symm
          _ ≤ ∫⁻ ω, (2 * ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω) + ε ω)) +
                2 * ENNReal.ofReal (sqDist (ε ω) 0)) ∂μ := lintegral_mono hpoint
          _ = (∫⁻ ω, 2 * ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω) + ε ω)) ∂μ) +
              (∫⁻ ω, 2 * ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) := by
            refine lintegral_add_left ?_ _
            exact (ENNReal.measurable_ofReal.comp
              (OMA.P_mo_342988.measurable_sqDist.comp
                ((hg'.comp hX).prodMk ((hf.comp hX).add hε)))).const_mul 2
          _ = 2 * (∫⁻ ω, ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω) + ε ω)) ∂μ) +
              2 * (∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) := by
            rw [lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num),
              lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num)]
      have heps_lt : 2 * (∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) < ⊤ :=
        ENNReal.mul_lt_top (by norm_num) (OMA.P_mo_342988.lintegral_sqDist_eps_lt_top hsecond)
      by_contra hne
      have hlt : 2 * (∫⁻ ω, ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω) + ε ω)) ∂μ) +
          2 * (∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.mpr hne), heps_lt⟩
      exact not_lt_of_ge hle_top hlt
    · have hh_memLp : ∀ i : Fin n, MemLp (fun ω => h ω i) 2 μ := by
        intro i
        refine ⟨((measurable_pi_apply i).comp hh_meas).aestronglyMeasurable, ?_⟩
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
        have hle_sq : (∫⁻ ω, ‖h ω i‖ₑ ^ 2 ∂μ) ≤
            ∫⁻ ω, ENNReal.ofReal (sqDist (g' (X ω)) (f (X ω))) ∂μ := by
          refine lintegral_mono fun ω => ?_
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          exact Finset.single_le_sum (f := fun j => (g' (X ω) j - f (X ω) j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have hlt_sq : (∫⁻ ω, ‖h ω i‖ₑ ^ 2 ∂μ) < ⊤ :=
          lt_of_le_of_lt hle_sq (lt_top_iff_ne_top.mpr hfin)
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt_sq.ne
      have hint_eps : Integrable (fun ω => sqDist (ε ω) 0) μ := by
        unfold sqDist
        refine integrable_finsetSum _ fun i _ => ?_
        simpa using OMA.P_mo_342988.sq_integrable_of_memLp_two (hsecond i)
      have hint_h : Integrable (fun ω => sqDist (g' (X ω)) (f (X ω))) μ := by
        unfold sqDist
        refine integrable_finsetSum _ fun i _ => ?_
        exact OMA.P_mo_342988.sq_integrable_of_memLp_two (hh_memLp i)
      have hint_cross : ∀ i : Fin n, Integrable (fun ω => h ω i * ε ω i) μ := fun i =>
        (hh_memLp i).integrable_mul (hsecond i)
      have hcross_zero : ∀ i : Fin n, (∫ ω, h ω i * ε ω i ∂μ) = 0 := by
        intro i
        have hind_i : IndepFun (fun ω => h ω i) (fun ω => ε ω i) μ :=
          hindep.comp ((measurable_pi_apply i).comp (hg'.sub hf)) (measurable_pi_apply i)
        have hmul := hind_i.integral_mul_eq_mul_integral
          ((measurable_pi_apply i).comp hh_meas).aestronglyMeasurable
          ((measurable_pi_apply i).comp hε).aestronglyMeasurable
        simpa [Pi.mul_apply, hcenter i] using hmul
      have hpoint_eq : (fun ω => sqDist (g' (X ω)) (f (X ω) + ε ω)) =
          fun ω => sqDist (ε ω) 0 + sqDist (g' (X ω)) (f (X ω)) -
            2 * ∑ i : Fin n, h ω i * ε ω i := by
        funext ω
        unfold sqDist
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [h, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, sub_zero]
        ring
      have hint_sum_cross : Integrable (fun ω => 2 * ∑ i : Fin n, h ω i * ε ω i) μ :=
        (integrable_finsetSum _ fun i _ => hint_cross i).const_mul 2
      have hint_add : Integrable (fun ω => sqDist (ε ω) 0 + sqDist (g' (X ω)) (f (X ω))) μ :=
        hint_eps.add hint_h
      have hint_lhs : Integrable (fun ω => sqDist (g' (X ω)) (f (X ω) + ε ω)) μ := by
        rw [hpoint_eq]
        exact hint_add.sub hint_sum_cross
      rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
          (Filter.Eventually.of_forall fun ω => OMA.P_mo_342988.sqDist_nonneg _ _),
        ← ofReal_integral_eq_lintegral_ofReal hint_eps
          (Filter.Eventually.of_forall fun ω => OMA.P_mo_342988.sqDist_nonneg _ _),
        ← ofReal_integral_eq_lintegral_ofReal hint_h
          (Filter.Eventually.of_forall fun ω => OMA.P_mo_342988.sqDist_nonneg _ _),
        ← ENNReal.ofReal_add
          (integral_nonneg fun ω => OMA.P_mo_342988.sqDist_nonneg _ _)
          (integral_nonneg fun ω => OMA.P_mo_342988.sqDist_nonneg _ _)]
      congr 1
      rw [hpoint_eq, integral_sub hint_add hint_sum_cross,
        integral_add hint_eps hint_h, integral_const_mul,
        integral_finset_sum _ fun i _ => hint_cross i]
      simp [hcross_zero]
  refine ⟨hrisk_eq, ?_, ?_⟩
  · rw [hrisk_eq]
    exact hdecomp g hg
  · have hrisk_f : modelRisk (modelLaw μ X ε f) f =
        ∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ := by
      have hrf : modelRisk (modelLaw μ X ε f) f =
          ∫⁻ ω, ENNReal.ofReal (sqDist (f (X ω)) (f (X ω) + ε ω)) ∂μ := by
        unfold modelRisk modelLaw
        have hmeas_int : Measurable (fun z : Vec m × Vec n => ENNReal.ofReal (sqDist (f z.1) z.2)) :=
          ENNReal.measurable_ofReal.comp
            (OMA.P_mo_342988.measurable_sqDist.comp ((hf.comp measurable_fst).prodMk measurable_snd))
        exact lintegral_map hmeas_int hmap
      rw [hrf, hdecomp f hf]
      simp [OMA.P_mo_342988.sqDist_self]
    rw [hrisk_f, hrisk_eq, hdecomp g hg]
    exact le_self_add

end OMA.P_mo_342988

theorem OMA.solution : type_of% @OMA.S_mo_342988.main :=
  OMA.P_mo_342988.solution_aux
