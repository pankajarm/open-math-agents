import OMAStatements.S_mo_374449
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_374449.main := by
  intro H _ _ _ hdim A
  constructor
  · intro _ _ _ μ _ _
    have hK : ∀ n : ℕ, ∃ K : Set H, IsCompact K ∧ μ Kᶜ < (n : ENNReal)⁻¹ := by
      intro n
      obtain ⟨K, -, hK, h⟩ := MeasurableSet.univ.exists_isCompact_diff_lt (measure_ne_top μ _)
        (ε := (n : ENNReal)⁻¹) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
      exact ⟨K, hK, by rwa [Set.compl_eq_univ_diff]⟩
    choose K hKc hKm using hK
    let S : Set H := ⋃ (n : ℕ) (g : A), (fun y => y + (g : H)) '' K n
    have hmeas : MeasurableSet S := by
      refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun g => ?_
      exact ((hKc n).image (by fun_prop)).measurableSet
    have hnull : μ Sᶜ = 0 := by
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n => ?_
      refine le_trans (measure_mono ?_) (hKm n).le
      apply Set.compl_subset_compl.2
      intro y hy
      exact Set.mem_iUnion₂.2 ⟨n, 0, y, hy, by simp⟩
    have hmeagre : IsMeagre {x : H | ∃ y ∈ S, x + y ∈ S} := by
      let D : ℕ × ℕ × A × A → Set H := fun p =>
        (fun q : H × H => (q.1 + (p.2.2.1 : H)) - (q.2 + (p.2.2.2 : H))) '' (K p.1 ×ˢ K p.2.1)
      have hD : ∀ p, IsMeagre (D p) := by
        intro p
        have hc : IsCompact (D p) := ((hKc _).prod (hKc _)).image (by fun_prop)
        have hnd : IsNowhereDense (D p) := by
          rw [hc.isClosed.isNowhereDense_iff]
          by_contra hne
          obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
          obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
            (mem_interior_iff_mem_nhds.1 hz)
          exact hdim (FiniteDimensional.of_isCompact_closedBall ℝ hr
            (hc.of_isClosed_subset Metric.isClosed_closedBall hsub))
        rw [isMeagre_iff_countable_union_isNowhereDense]
        exact ⟨{D p}, by simpa using hnd, Set.countable_singleton _, by simp⟩
      refine IsMeagre.mono ?_ (isMeagre_iUnion hD)
      rintro x ⟨y, hy, hxy⟩
      obtain ⟨n, g, u, hu, hue⟩ := Set.mem_iUnion₂.1 hy
      obtain ⟨m, g', v, hv, hve⟩ := Set.mem_iUnion₂.1 hxy
      refine Set.mem_iUnion.2 ⟨(m, n, g', g), (v, u), ⟨hv, hu⟩, ?_⟩
      simp only at hue hve ⊢
      rw [hve, hue]; abel
    refine ⟨S, hmeas, hnull, ?_, hmeagre, ?_⟩
    · intro y hy h hh
      obtain ⟨n, g, u, hu, hue⟩ := Set.mem_iUnion₂.1 hy
      refine Set.mem_iUnion₂.2 ⟨n, g + ⟨h, hh⟩, u, hu, ?_⟩
      simp only at hue ⊢
      rw [← hue]; simp [add_assoc]
    · have := dense_of_mem_residual (show {x : H | ∃ y ∈ S, x + y ∈ S}ᶜ ∈ residual H from hmeagre)
      refine this.mono ?_
      intro x hx y hy h
      exact hx ⟨y, hy, h⟩
  · intro a ha hsum
    have hpos : 0 < OMA.S_mo_374449.theta A a 0 :=
      (hsum 0).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
    refine ⟨hpos, ?_⟩
    intro I c ξ hc δ hδ
    by_contra hcon
    rw [not_le] at hcon
    set T0 := OMA.S_mo_374449.theta A a 0 with hT0
    set ε := (T0 / 2 - δ) / 4 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨s, hs⟩ : ∃ s : Finset I, ∑' i : {i // i ∉ s}, ‖c i‖ < ε :=
      ((tendsto_tsum_compl_atTop_zero (fun i => ‖c i‖)).eventually (gt_mem_nhds hε0)).exists
    let W : Submodule ℝ H := Submodule.span ℝ (ξ '' (s : Set I))
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (s.finite_toSet.image ξ)
    have hinf : ¬ FiniteDimensional ℝ Wᗮ := by
      intro h
      apply hdim
      have : FiniteDimensional ℝ (W ⊔ Wᗮ : Submodule ℝ H) := Submodule.finiteDimensional_sup _ _
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection] at this
      exact Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℝ H) ≃ₗ[ℝ] H)
    obtain ⟨e, he, heW⟩ : ∃ e : ℕ → H, Orthonormal ℝ e ∧ ∀ k, e k ∈ Wᗮ := by
      obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ Wᗮ
      have hw : w.Infinite := by
        intro hfin
        apply hinf
        have : Fintype w := hfin.fintype
        exact Module.Finite.of_basis b.toOrthonormalBasis.toBasis
      let f := hw.natEmbedding
      refine ⟨fun k => (b (f k) : H), ?_, fun k => (b (f k)).2⟩
      exact (b.orthonormal.comp f f.injective).comp_linearIsometry Wᗮ.subtypeₗᵢ
    have hF : ∀ x ∈ Wᗮ, |OMA.S_mo_374449.fourier c ξ x - OMA.S_mo_374449.fourier c ξ 0| ≤ 2 * ε := by
      intro x hx
      have hsm : ∀ z : H, Summable (fun i => c i * Complex.exp (↑(inner ℝ (ξ i) z) * Complex.I)) := by
        intro z
        refine Summable.of_norm_bounded hc fun i => ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      unfold OMA.S_mo_374449.fourier
      rw [← Complex.sub_re, ← (hsm x).tsum_sub (hsm 0)]
      refine le_trans (Complex.abs_re_le_norm _) ?_
      set d := fun i => c i * Complex.exp (↑(inner ℝ (ξ i) x) * Complex.I)
        - c i * Complex.exp (↑(inner ℝ (ξ i) 0) * Complex.I) with hd
      have hd0 : ∀ i ∈ s, d i = 0 := by
        intro i hi
        have : inner ℝ (ξ i) x = (0 : ℝ) :=
          hx (ξ i) (Submodule.subset_span ⟨i, hi, rfl⟩)
        simp [hd, this]
      have hdle : ∀ i, ‖d i‖ ≤ 2 * ‖c i‖ := by
        intro i
        refine le_trans (norm_sub_le _ _) ?_
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        linarith
      have hdn : Summable (fun i => ‖d i‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdle (hc.mul_left 2)
      refine le_trans (norm_tsum_le_tsum_norm hdn) ?_
      rw [← hdn.sum_add_tsum_subtype_compl s, Finset.sum_eq_zero (fun i hi => by rw [hd0 i hi, norm_zero]),
        zero_add]
      refine le_trans (Summable.tsum_le_tsum (fun i : {i // i ∉ s} => hdle i) (hdn.subtype _)
        ((hc.mul_left 2).subtype _)) ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hs.le zero_le_two
    set η := T0 - 2 * δ - 2 * ε with hη
    set C := T0 + 2 * δ + 2 * ε with hC
    have hη0 : 0 < η := by rw [hη, hε]; linarith
    have hθ : ∀ x ∈ Wᗮ, η ≤ OMA.S_mo_374449.theta A a x ∧ OMA.S_mo_374449.theta A a x ≤ C := by
      intro x hx
      have h1 := abs_le.1 (hδ x)
      have h2 := abs_le.1 (hδ 0)
      have h3 := abs_le.1 (hF x hx)
      rw [← hT0] at h2
      constructor
      · rw [hη]; linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
      · rw [hC]; linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have hC0 : 0 ≤ C := le_trans hη0.le (le_trans (hθ 0 (zero_mem _)).1 (hθ 0 (zero_mem _)).2)
    let w : A → ℝ := fun h => OMA.S_mo_374449.gauss a h.val 0
    have hw : Summable w := hsum 0
    have hw0 : ∀ h, 0 ≤ w h := fun h => (Real.exp_pos _).le
    have hwT : ∑' h, w h = T0 := rfl
    have key : ∀ r : ℝ, η ≤ Real.exp (-a * r ^ 2) * T0 := by
      intro r
      have step : ∀ (M : ℝ), 0 < M → ∀ t : Finset A, η ≤ Real.exp (-a * r ^ 2) * T0
          + Real.exp (a * r ^ 2) * (M * (∑' h : {h // h ∉ t}, w h) + C / M) / 2 := by
        intro M hM t
        let g : ℕ → A → ℝ := fun k h => OMA.S_mo_374449.gauss a h.val (r • e k)
        have hlim : Tendsto (fun k => ∑ h ∈ t, g k h) atTop
            (𝓝 (∑ h ∈ t, Real.exp (-a * r ^ 2) * w h)) := by
          refine tendsto_finset_sum _ fun h _ => ?_
          have hin : Tendsto (fun k => inner ℝ (h : H) (e k)) atTop (𝓝 0) := by
            have h1 := (he.inner_products_summable (h : H)).tendsto_atTop_zero
            have h2 := h1.sqrt
            simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h2
            rw [tendsto_zero_iff_norm_tendsto_zero]
            simpa only [real_inner_comm] using h2
          have hg : ∀ k, g k h = Real.exp (-a * (‖(h : H)‖ ^ 2 + 2 * (r * inner ℝ (h : H) (e k)) + r ^ 2)) := by
            intro k
            simp only [g, OMA.S_mo_374449.gauss]
            rw [norm_add_sq_real, real_inner_smul_right, norm_smul, he.1 k, mul_one,
              Real.norm_eq_abs, sq_abs]
          have hv : Real.exp (-a * r ^ 2) * w h
              = Real.exp (-a * (‖(h : H)‖ ^ 2 + 2 * (r * 0) + r ^ 2)) := by
            simp only [w, OMA.S_mo_374449.gauss, add_zero]
            rw [← Real.exp_add]; congr 1; ring
          rw [hv]
          simp only [hg]
          exact (Real.continuous_exp.tendsto _).comp
            (((tendsto_const_nhds.add ((hin.const_mul r).const_mul 2)).add tendsto_const_nhds).const_mul (-a))
        have hbound : ∀ k, η ≤ (∑ h ∈ t, g k h)
            + Real.exp (a * r ^ 2) * (M * (∑' h : {h // h ∉ t}, w h) + C / M) / 2 := by
          intro k
          have hmem : ∀ q : ℝ, q • e k ∈ Wᗮ := fun q => Submodule.smul_mem _ _ (heW k)
          have hg1 : Summable (g k) := hsum _
          let g2 : A → ℝ := fun h => OMA.S_mo_374449.gauss a h.val ((2 * r) • e k)
          have hg2 : Summable g2 := hsum _
          have hg2C : ∑' h : {h // h ∉ t}, g2 h ≤ C :=
            le_trans (hg2.tsum_subtype_le g2 {h | h ∉ t} (fun _ => (Real.exp_pos _).le))
              (hθ _ (hmem _)).2
          have hpt : ∀ h : A, g k h ≤ Real.exp (a * r ^ 2) * (M * w h + g2 h / M) / 2 := by
            intro h
            have hsq : g k h ^ 2 = Real.exp (a * r ^ 2) ^ 2 * (w h * g2 h) := by
              simp only [g, g2, w, OMA.S_mo_374449.gauss, add_zero]
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
              push_cast
              congr 1
              rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_smul_right,
                norm_smul, norm_smul, he.1 k, mul_one, mul_one,
                Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
              ring
            have hg20 : 0 ≤ g2 h := (Real.exp_pos _).le
            have hR : 0 ≤ Real.exp (a * r ^ 2) * (M * w h + g2 h / M) / 2 := by
              have := hw0 h
              positivity
            refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le hR two_ne_zero).1 ?_
            change g k h ^ 2 ≤ _
            rw [hsq, div_pow, mul_pow, mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hprod : w h * g2 h = (M * w h) * (g2 h / M) := by field_simp
            rw [hprod]
            nlinarith [sq_nonneg (M * w h - g2 h / M)]
          have htail : ∑' h : {h // h ∉ t}, g k h
              ≤ Real.exp (a * r ^ 2) * (M * (∑' h : {h // h ∉ t}, w h) + C / M) / 2 := by
            have hs1 : Summable (fun h : {h // h ∉ t} => M * w h) := (hw.subtype _).mul_left M
            have hs2 : Summable (fun h : {h // h ∉ t} => g2 h / M) := (hg2.subtype _).div_const M
            refine le_trans (Summable.tsum_le_tsum (fun h : {h // h ∉ t} => hpt h) (hg1.subtype _)
              (((hs1.add hs2).mul_left _).div_const 2)) ?_
            rw [tsum_div_const, tsum_mul_left, hs1.tsum_add hs2, tsum_mul_left, tsum_div_const]
            gcongr
          refine le_trans (hθ _ (hmem r)).1 ?_
          change ∑' h, g k h ≤ _
          rw [← hg1.sum_add_tsum_subtype_compl t]
          linarith
        have := ge_of_tendsto' (hlim.add_const _) hbound
        refine le_trans this ?_
        rw [← Finset.mul_sum]
        have : ∑ h ∈ t, w h ≤ T0 := hwT ▸ hw.sum_le_tsum t (fun h _ => hw0 h)
        have := mul_le_mul_of_nonneg_left this (Real.exp_pos (-a * r ^ 2)).le
        linarith
      have step2 : ∀ M : ℝ, 0 < M → η ≤ Real.exp (-a * r ^ 2) * T0
          + Real.exp (a * r ^ 2) * (C / M) / 2 := by
        intro M hM
        have h0 := tendsto_tsum_compl_atTop_zero w
        have := (((h0.const_mul M).add_const (C / M)).const_mul (Real.exp (a * r ^ 2))).div_const 2
          |>.const_add (Real.exp (-a * r ^ 2) * T0)
        rw [mul_zero, zero_add] at this
        exact ge_of_tendsto' this (step M hM)
      have h3 : Tendsto (fun M : ℝ => Real.exp (-a * r ^ 2) * T0
          + Real.exp (a * r ^ 2) * (C / M) / 2) atTop
          (𝓝 (Real.exp (-a * r ^ 2) * T0 + Real.exp (a * r ^ 2) * 0 / 2)) :=
        (((tendsto_id.const_div_atTop C).const_mul _).div_const 2).const_add _
      rw [mul_zero, zero_div, add_zero] at h3
      exact ge_of_tendsto h3 ((eventually_gt_atTop 0).mono step2)
    have hfin : Tendsto (fun r : ℝ => Real.exp (-a * r ^ 2) * T0) atTop (𝓝 (0 * T0)) := by
      refine Tendsto.mul_const _ (Real.tendsto_exp_atBot.comp ?_)
      exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_neg_of_pos ha)
    rw [zero_mul] at hfin
    exact absurd (ge_of_tendsto' hfin key) (not_le.2 hη0)
