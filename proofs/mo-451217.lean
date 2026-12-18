import OMAStatements.S_mo_451217

open MeasureTheory ProbabilityTheory

private lemma lintegral_fin_prod {m : ℕ} (f : Fin m → ℝ → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin m → ℝ, ∏ i : Fin m, f i (x i) = ∏ i : Fin m, ∫⁻ t : ℝ, f i t := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    exact Measure.pi_univ _
  | succ m ih =>
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have heq : ∫⁻ x : Fin (m + 1) → ℝ, ∏ i : Fin (m + 1), f i (x i) =
        ∫⁻ p : ℝ × (Fin m → ℝ), f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i) := by
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).measurableEmbedding]
      congr 1; ext x
      simp [Fin.prod_univ_succ, Fin.tail]
    have hmul : ∫⁻ p : ℝ × (Fin m → ℝ), f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i) ∂((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) =
        (∫⁻ t : ℝ, f 0 t) * ∫⁻ y : Fin m → ℝ, ∏ i : Fin m, f i.succ (y i) :=
      lintegral_prod_mul (hf 0).aemeasurable
        (Finset.measurable_prod Finset.univ fun (i : Fin m) _ => (hf i.succ).comp (measurable_pi_apply i)).aemeasurable
    rw [heq, Measure.volume_eq_prod, hmul, ih (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

theorem OMA.solution : type_of% @OMA.S_mo_451217.main := by
  intro Ω _ μ n γ hγ X hX hind hlaw a
  have hprob : IsProbabilityMeasure μ := by
    constructor
    have h0 := congrArg (fun ν : Measure ℝ => ν Set.univ) (hlaw 0)
    rw [Measure.map_apply (hX 0) MeasurableSet.univ, Set.preimage_univ] at h0
    have : Fact (0 < γ) := ⟨hγ⟩
    rw [h0, measure_univ]
  have hbelow_meas : MeasurableSet (OMA.S_mo_451217.below (m := n + 1) a) := by
    have heq : OMA.S_mo_451217.below (m := n + 1) a =
        ⋂ k : Fin (n + 1), (fun x : Fin (n + 1) → ℝ => OMA.S_mo_451217.partialSum x k) ⁻¹' Set.Iic a := by
      ext x; simp [OMA.S_mo_451217.below]
    rw [heq]
    refine MeasurableSet.iInter fun k => ?_
    refine measurableSet_Iic.preimage ?_
    unfold OMA.S_mo_451217.partialSum
    exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hset : {ω | OMA.S_mo_451217.runningMax (fun i => X i ω) ≤ a} =
      (fun ω i => X i ω) ⁻¹' OMA.S_mo_451217.below (m := n + 1) a := by
    ext ω
    simp [OMA.S_mo_451217.runningMax, OMA.S_mo_451217.below, Finset.sup'_le_iff]
  have hX_meas : Measurable (fun ω i => X i ω) := measurable_pi_lambda _ hX
  have hmap : μ.map (fun ω i => X i ω) = Measure.pi (fun _ : Fin (n + 1) => cauchyMeasure 0 γ) := by
    have hpi := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).mp hind
    rw [hpi]
    congr 1
    funext i
    exact hlaw i
  have hreal : μ.real {ω | OMA.S_mo_451217.runningMax (fun i => X i ω) ≤ a} =
      (Measure.pi (fun _ : Fin (n + 1) => cauchyMeasure 0 γ)).real (OMA.S_mo_451217.below (m := n + 1) a) := by
    rw [hset, Measure.real_def, Measure.real_def, ← Measure.map_apply hX_meas hbelow_meas, hmap]
  rw [hreal]
  have hcauchy : cauchyMeasure 0 γ = volume.withDensity (cauchyPDF 0 γ) := by
    unfold cauchyMeasure
    rw [if_neg hγ.ne']
  have hpi_wd : Measure.pi (fun _ : Fin (n + 1) => cauchyMeasure 0 γ) =
      volume.withDensity (fun x : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), cauchyPDF 0 γ (x i)) := by
    apply Measure.pi_eq
    intro s hs
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    simp_rw [hcauchy, withDensity_apply _ (hs _)]
    have h1 : ∫⁻ x in Set.univ.pi s, ∏ i : Fin (n + 1), cauchyPDF 0 γ (x i) =
        ∫⁻ x : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), (s i).indicator (cauchyPDF 0 γ) (x i) := by
      rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
      congr 1; ext x
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx]
        exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i trivial) _).symm
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_univ_pi, not_forall] at hx
        obtain ⟨i, hi⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
    rw [h1]
    simp_rw [← lintegral_indicator (hs _)]
    exact lintegral_fin_prod (fun i => (s i).indicator (cauchyPDF 0 γ))
      (fun i => (measurable_cauchyPDF 0 γ).indicator (hs i))
  rw [hpi_wd, Measure.real_def, withDensity_apply _ hbelow_meas]
  have hpdf_nonneg : ∀ x : ℝ, 0 ≤ cauchyPDFReal 0 γ x := fun x => by
    unfold cauchyPDFReal; positivity
  have hnonneg : ∀ x : Fin (n + 1) → ℝ, 0 ≤ ∏ i : Fin (n + 1), cauchyPDFReal 0 γ (x i) :=
    fun x => Finset.prod_nonneg fun i _ => hpdf_nonneg (x i)
  have heq_ofReal : (fun x : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), cauchyPDF 0 γ (x i)) =
      fun x : Fin (n + 1) → ℝ => ENNReal.ofReal (∏ i : Fin (n + 1), cauchyPDFReal 0 γ (x i)) := by
    ext x
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hpdf_nonneg (x i))]
    rfl
  rw [heq_ofReal, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg)]
  exact (Finset.measurable_prod _ fun i _ =>
    (measurable_cauchyPDFReal 0 γ).comp (measurable_pi_apply i)).aestronglyMeasurable
