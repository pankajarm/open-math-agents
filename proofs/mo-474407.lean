import OMAStatements.S_mo_474407
import Mathlib

namespace OMA.W3040.B

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_474407

theorem sq_int {X : Type} [MeasurableSpace X] (ρ : Measure X) (a b : Lp ℝ 2 ρ) (A B : X → ℝ)
    (hA : A =ᵐ[ρ] a) (hB : B =ᵐ[ρ] b) :
    Integrable (fun x => (A x - B x) ^ 2) ρ ∧ ∫ x, (A x - B x) ^ 2 ∂ρ = ‖a - b‖ ^ 2 := by
  have h1 : (fun x => (A x - B x) ^ 2) =ᵐ[ρ] fun x => ((a - b : Lp ℝ 2 ρ) x) ^ 2 := by
    filter_upwards [hA, hB, Lp.coeFn_sub a b] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
    rfl
  constructor
  · exact (Lp.memLp (a - b)).integrable_sq.congr h1.symm
  · rw [integral_congr_ae h1]
    have := MeasureTheory.L2.inner_def (𝕜 := ℝ) (a - b) (a - b)
    rw [← real_inner_self_eq_norm_sq (a - b), this]
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    simp [sq]

theorem exists_idx {X : Type} [MeasurableSpace X] {ρ : Measure X} (q : ℕ → Lp ℝ 2 ρ)
    (hq : DenseRange q) (m : ℕ) (h : Lp ℝ 2 ρ) : ∃ k, ‖h - q k‖ < (1 / 2 : ℝ) ^ m := by
  obtain ⟨k, hk⟩ := hq.exists_dist_lt h (by positivity : (0 : ℝ) < (1 / 2) ^ m)
  exact ⟨k, by rwa [dist_eq_norm] at hk⟩

open Classical in
noncomputable def idx {X : Type} [MeasurableSpace X] {ρ : Measure X} (q : ℕ → Lp ℝ 2 ρ)
    (hq : DenseRange q) (m : ℕ) (h : Lp ℝ 2 ρ) : ℕ :=
  Nat.find (exists_idx q hq m h)

theorem idx_spec {X : Type} [MeasurableSpace X] {ρ : Measure X} (q : ℕ → Lp ℝ 2 ρ)
    (hq : DenseRange q) (m : ℕ) (h : Lp ℝ 2 ρ) : ‖q (idx q hq m h) - h‖ < (1 / 2 : ℝ) ^ m := by
  rw [norm_sub_rev]
  classical
  exact Nat.find_spec (exists_idx q hq m h)

noncomputable def EE {X : Type} [MeasurableSpace X] {ρ : Measure X} (q : ℕ → Lp ℝ 2 ρ)
    (hq : DenseRange q) (p : Lp ℝ 2 ρ × X) : ℝ :=
  liminf (fun m => (q (idx q hq m p.1) : X → ℝ) p.2) atTop

theorem meas_step {X : Type} [MeasurableSpace X] {ρ : Measure X}
    [MeasurableSpace (Lp ℝ 2 ρ)] [BorelSpace (Lp ℝ 2 ρ)] (q : ℕ → Lp ℝ 2 ρ)
    (hq : DenseRange q) (m : ℕ) :
    Measurable (fun p : Lp ℝ 2 ρ × X => (q (idx q hq m p.1) : X → ℝ) p.2) := by
  classical
  have := Measurable.find (f := fun n (p : Lp ℝ 2 ρ × X) => (q n : X → ℝ) p.2)
    (p := fun n (p : Lp ℝ 2 ρ × X) => ‖p.1 - q n‖ < (1 / 2 : ℝ) ^ m)
    (fun n => ((Lp.stronglyMeasurable (q n)).measurable).comp measurable_snd)
    (fun n => measurableSet_lt
      (((continuous_norm.comp (continuous_id.sub continuous_const)).measurable).comp
        measurable_fst) measurable_const)
    (fun p => exists_idx q hq m p.1)
  exact this

theorem meas_EE {X : Type} [MeasurableSpace X] {ρ : Measure X}
    [MeasurableSpace (Lp ℝ 2 ρ)] [BorelSpace (Lp ℝ 2 ρ)] (q : ℕ → Lp ℝ 2 ρ)
    (hq : DenseRange q) : Measurable (EE q hq) :=
  Measurable.liminf (fun m => meas_step q hq m)

theorem ae_conv {X : Type} [MeasurableSpace X] {ρ : Measure X} (q : ℕ → Lp ℝ 2 ρ)
    (hq : DenseRange q) (h : Lp ℝ 2 ρ) :
    ∀ᵐ x ∂ρ, Tendsto (fun m => (q (idx q hq m h) : X → ℝ) x) atTop (𝓝 (h x)) := by
  set a := fun m => q (idx q hq m h) with ha_def
  have ha : ∀ m, ‖a m - h‖ < (1 / 2 : ℝ) ^ m := fun m => idx_spec q hq m h
  have hsq : ∀ m, Integrable (fun x => ((a m) x - h x) ^ 2) ρ ∧
      ∫ x, ((a m) x - h x) ^ 2 ∂ρ = ‖a m - h‖ ^ 2 :=
    fun m => sq_int ρ (a m) h _ _ (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
  let G : ℕ → X → ENNReal := fun m x => ENNReal.ofReal (((a m) x - h x) ^ 2)
  have hGm : ∀ m, Measurable (G m) := fun m =>
    ((((Lp.stronglyMeasurable (a m)).measurable.sub
      (Lp.stronglyMeasurable h).measurable).pow_const 2)).ennreal_ofReal
  have hGi : ∀ m, ∫⁻ x, G m x ∂ρ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ m) := by
    intro m
    rw [← ofReal_integral_eq_lintegral_ofReal (hsq m).1 (ae_of_all _ (fun x => sq_nonneg _)),
      (hsq m).2]
    apply ENNReal.ofReal_le_ofReal
    have h0 : 0 ≤ ‖a m - h‖ := norm_nonneg _
    calc ‖a m - h‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ m) ^ 2 := pow_le_pow_left₀ h0 (ha m).le 2
      _ = (1 / 4 : ℝ) ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have htot : ∫⁻ x, ∑' m, G m x ∂ρ ≠ ⊤ := by
    rw [lintegral_tsum (fun m => (hGm m).aemeasurable)]
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hGi)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hfin := ae_lt_top (Measurable.tsum hGm) htot
  filter_upwards [hfin] with x hx
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h2 : Tendsto (fun m => ((a m) x - h x) ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa [G, Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
  have h3 : Tendsto (fun m => |(a m) x - h x|) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h2
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
  have h4 : Tendsto (fun m => (a m) x - h x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using h3
  have := h4.add_const (h x)
  simpa using this

theorem ae_EE {X : Type} [MeasurableSpace X] {ρ : Measure X} (q : ℕ → Lp ℝ 2 ρ)
    (hq : DenseRange q) (h : Lp ℝ 2 ρ) : ∀ᵐ x ∂ρ, EE q hq (h, x) = h x := by
  filter_upwards [ae_conv q hq h] with x hx
  exact hx.liminf_eq

theorem slln_wrap {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D] {P : Measure Ω}
    {μ : Measure D} (Z : ℕ → Ω → D) (hZ : Draws P μ Z) (φ : D → ℝ) (hφ : Measurable φ)
    (hint : Integrable φ μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => OMA.S_mo_474407.average n (fun i => φ (Z i ω))) atTop (𝓝 (∫ d, φ d ∂μ)) := by
  have hmap : ∀ i, P.map (Z i) = μ := fun i => (hZ.1 i).map_eq
  have hmeas : ∀ i, Measurable (Z i) := fun i => (hZ.1 i).measurable
  have hint0 : Integrable (φ ∘ Z 0) P := by
    have : Integrable φ (P.map (Z 0)) := by rw [hmap 0]; exact hint
    exact this.comp_measurable (hmeas 0)
  have hindep : Pairwise (fun i j => IndepFun (φ ∘ Z i) (φ ∘ Z j) P) :=
    fun i j hij => (hZ.2.indepFun hij).comp hφ hφ
  have hident : ∀ i, IdentDistrib (φ ∘ Z i) (φ ∘ Z 0) P P := fun i =>
    (⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, by rw [hmap i, hmap 0]⟩ :
      IdentDistrib (Z i) (Z 0) P P).comp hφ
  have hE : ∫ ω, (φ ∘ Z 0) ω ∂P = ∫ d, φ d ∂μ := by
    rw [← hmap 0, integral_map (hmeas 0).aemeasurable hφ.aestronglyMeasurable]
    rfl
  filter_upwards [strong_law_ae_real (fun i => φ ∘ Z i) hint0 hindep hident] with ω hω
  rw [← hE]
  exact hω

theorem final :
    ∀ (X : Type) [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
      [TopologicalSpace.SeparableSpace (H ρ)] [MeasurableSpace (H ρ)] [BorelSpace (H ρ)],
    ∃ E : H ρ × X → ℝ, Measurable E ∧
      (∀ f, ∀ᵐ x ∂ρ, E (f,x) = f x) ∧
      (∀ f g, Integrable (fun x => (E (f,x) - E (g,x))^2) ρ ∧
        (∫ x, (E (f,x) - E (g,x))^2 ∂ρ) = ‖f-g‖^2) ∧
      ∀ (D : Type) [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
        (f g : D → H ρ), Measurable f → Measurable g →
        Integrable (fun d => ‖f d - g d‖^2) μ →
        let R := ∫ d, ‖f d - g d‖^2 ∂μ
        let L := fun z : D × X => (E (f z.1,z.2) - E (g z.1,z.2))^2
        Integrable L (μ.prod ρ) ∧ (∫ z, L z ∂μ.prod ρ) = R ∧
        ∀ (Ω Ξ : Type) [MeasurableSpace Ω] [MeasurableSpace Ξ]
          (P : Measure Ω) (Q : Measure Ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
          (Z : ℕ → Ω → D) (S : ℕ → Ξ → X), Draws P μ Z → Draws Q ρ S →
          ∀ᵐ ω ∂P, ∀ᵐ ξ ∂Q,
            let B := fun n => OMA.S_mo_474407.average n fun i => ‖f (Z i ω) - g (Z i ω)‖^2
            Tendsto B atTop (𝓝 R) ∧
            ∀ n, Tendsto
              (fun m => OMA.S_mo_474407.average n fun i => OMA.S_mo_474407.average m fun j => L (Z i ω,S j ξ))
              atTop (𝓝 (B n)) := by
  intro X _ ρ _ _ _ _
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (H ρ)
  have hE : Measurable (EE q hq) := meas_EE q hq
  have part2 : ∀ f g : H ρ, Integrable (fun x => (EE q hq (f,x) - EE q hq (g,x))^2) ρ ∧
      (∫ x, (EE q hq (f,x) - EE q hq (g,x))^2 ∂ρ) = ‖f-g‖^2 :=
    fun f g => sq_int ρ f g _ _ (ae_EE q hq f) (ae_EE q hq g)
  refine ⟨EE q hq, hE, ae_EE q hq, part2, ?_⟩
  intro D _ μ _ f g hf hg hint R L
  have hfg : Measurable (fun d => ‖f d - g d‖ ^ 2) := ((hf.sub hg).norm).pow_const 2
  have hL : Measurable L :=
    ((hE.comp ((hf.comp measurable_fst).prodMk measurable_snd)).sub
      (hE.comp ((hg.comp measurable_fst).prodMk measurable_snd))).pow_const 2
  have hsec : ∀ d, Integrable (fun x => L (d, x)) ρ ∧ ∫ x, L (d, x) ∂ρ = ‖f d - g d‖ ^ 2 :=
    fun d => part2 (f d) (g d)
  have hLint : Integrable L (μ.prod ρ) := by
    rw [integrable_prod_iff hL.aestronglyMeasurable]
    refine ⟨ae_of_all _ (fun d => (hsec d).1), ?_⟩
    refine hint.congr (ae_of_all _ (fun d => ?_))
    simp only
    rw [← (hsec d).2]
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
  refine ⟨hLint, ?_, ?_⟩
  · rw [integral_prod L hLint]
    exact integral_congr_ae (ae_of_all _ (fun d => (hsec d).2))
  · intro Ω Ξ _ _ P Q _ _ Z S hZ hS
    have SL1 := slln_wrap Z hZ (fun d => ‖f d - g d‖ ^ 2) hfg hint
    have SL2 : ∀ d, ∀ᵐ ξ ∂Q, Tendsto (fun m => OMA.S_mo_474407.average m (fun j => L (d, S j ξ))) atTop
        (𝓝 (‖f d - g d‖ ^ 2)) := by
      intro d
      have := slln_wrap S hS (fun x => L (d, x)) (hL.comp measurable_prodMk_left) (hsec d).1
      rw [(hsec d).2] at this
      exact this
    filter_upwards [SL1] with ω hω
    have hall : ∀ᵐ ξ ∂Q, ∀ i, Tendsto (fun m => OMA.S_mo_474407.average m (fun j => L (Z i ω, S j ξ))) atTop
        (𝓝 (‖f (Z i ω) - g (Z i ω)‖ ^ 2)) := ae_all_iff.2 (fun i => SL2 (Z i ω))
    filter_upwards [hall] with ξ hξ
    intro B
    refine ⟨hω, fun n => ?_⟩
    unfold OMA.S_mo_474407.average
    apply Tendsto.div_const
    apply tendsto_finsetSum
    intro i _
    exact hξ i

end OMA.W3040.B

theorem OMA.solution : type_of% @OMA.S_mo_474407.main := OMA.W3040.B.final
