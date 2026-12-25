import OMAStatements.S_mo_303892
import Mathlib

namespace OMA_H_S
open MeasureTheory ProbabilityTheory OMA.S_mo_303892

lemma lam_pos (k : ℤ × ℤ) : 0 < lam k := by unfold lam; positivity

lemma svar (k : ℤ × ℤ) : (stationaryVar k : ℝ) = 1 / (2 * lam k) := by
  have := lam_pos k
  exact Real.coe_toNNReal _ (by positivity)

lemma part1 (t : ℝ) (ht : 0 ≤ t) :
    Measure.map (fun z : ℤ × ℤ → ℝ × ℝ => fun k => Real.exp (-(lam k * t)) * (z k).1 + (z k).2)
        (Measure.infinitePi fun k => (gaussianReal 0 (stationaryVar k)).prod (gaussianReal 0 (noiseVar t k)))
        = mu := by
  refine (Measure.infinitePi_map_pi
    (μ := fun k => (gaussianReal 0 (stationaryVar k)).prod (gaussianReal 0 (noiseVar t k)))
    (f := fun k (p : ℝ × ℝ) => Real.exp (-(lam k * t)) * p.1 + p.2) (fun k => by fun_prop)).trans ?_
  unfold mu
  congr 1
  funext k
  have hl := lam_pos k
  set c := Real.exp (-(lam k * t)) with hc
  have e : (fun p : ℝ × ℝ => c * p.1 + p.2) = (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map (c * ·) id := rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Measure.map_id, gaussianReal_map_const_mul]
  rw [← Measure.conv, gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · apply NNReal.eq
    have h1 : Real.exp (-(2 * lam k * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_nonneg hl.le ht
      linarith
    have hn : (noiseVar t k : ℝ) = (1 - Real.exp (-(2 * lam k * t))) / (2 * lam k) :=
      Real.coe_toNNReal _ (div_nonneg (by linarith) (by positivity))
    have h2 : c ^ 2 = Real.exp (-(2 * lam k * t)) := by
      rw [hc, sq, ← Real.exp_add]; ring_nf
    push_cast
    rw [svar, hn, h2]
    field_simp
    ring

lemma summ (α : ℝ) (hα : 0 < α) : Summable fun k : ℤ × ℤ => lam k ^ (-α) * (1 / (2 * lam k)) := by
  have h := EisensteinSeries.summable_one_div_norm_rpow (k := 2 + 2 * α) (by linarith)
  have h' := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr h
  refine Summable.of_norm_bounded_eventually h' ?_
  have : ∀ᶠ k : ℤ × ℤ in Filter.cofinite, k ≠ 0 := Filter.eventually_cofinite_ne 0
  filter_upwards [this] with k hk
  have hl := lam_pos k
  set x := (finTwoArrowEquiv ℤ).symm k with hx
  have hx0 : x ≠ 0 := by
    intro h0
    apply hk
    have := congrArg (finTwoArrowEquiv ℤ) h0
    rw [hx, Equiv.apply_symm_apply] at this
    rw [this]; rfl
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hle : ‖x‖ ^ 2 ≤ lam k := by
    have : ‖x‖ ≤ Real.sqrt (lam k) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Int.norm_eq_abs]
      apply Real.abs_le_sqrt
      unfold lam
      fin_cases i <;> simp [hx] <;> nlinarith [sq_nonneg (k.1:ℝ), sq_nonneg (k.2:ℝ)]
    calc ‖x‖ ^ 2 ≤ Real.sqrt (lam k) ^ 2 := by gcongr
      _ = lam k := Real.sq_sqrt hl.le
  rw [Real.norm_of_nonneg (by positivity)]
  show _ ≤ ‖x‖ ^ (-(2 + 2 * α))
  have e1 : lam k ^ (-α) * (1 / (2 * lam k)) = (1/2) * lam k ^ (-(1+α)) := by
    rw [neg_add, Real.rpow_add hl, Real.rpow_neg_one]; field_simp
  have e2 : ‖x‖ ^ (-(2 + 2 * α)) = (‖x‖^2) ^ (-(1+α)) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hn.le]; congr 1; push_cast; ring
  rw [e1, e2]
  have h3 : lam k ^ (-(1+α)) ≤ (‖x‖^2) ^ (-(1+α)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
  have h4 : 0 ≤ lam k ^ (-(1+α)) := by positivity
  linarith

lemma mp (k : ℤ × ℤ) : MeasurePreserving (fun x : ℤ × ℤ → ℝ => x k) mu (gaussianReal 0 (stationaryVar k)) :=
  measurePreserving_eval_infinitePi _ k

lemma sq_int (k : ℤ × ℤ) : ∫⁻ x, ENNReal.ofReal (x k ^ 2) ∂mu = ENNReal.ofReal (1 / (2 * lam k)) := by
  rw [(mp k).lintegral_comp (f := fun y => ENNReal.ofReal (y^2)) (by fun_prop)]
  have hm : MemLp id 2 (gaussianReal 0 (stationaryVar k)) := memLp_id_gaussianReal 2
  have hi : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 (stationaryVar k)) := hm.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => sq_nonneg y)]
  congr 1
  have := variance_id_gaussianReal (μ := 0) (v := stationaryVar k)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at this
  simpa [svar] using this

lemma part2 (α : ℝ) (hα : 0 < α) : ∀ᵐ x ∂mu, Summable fun k => lam k ^ (-α) * x k ^ 2 := by
  have hnn : ∀ (x : ℤ × ℤ → ℝ) k, 0 ≤ lam k ^ (-α) * x k ^ 2 := fun x k =>
    mul_nonneg (Real.rpow_nonneg (lam_pos k).le _) (sq_nonneg _)
  have hm : ∀ k : ℤ × ℤ, Measurable fun x : ℤ × ℤ → ℝ => ENNReal.ofReal (lam k ^ (-α) * x k ^ 2) :=
    fun k => by fun_prop
  have h : ∫⁻ x, ∑' k, ENNReal.ofReal (lam k ^ (-α) * x k ^ 2) ∂mu ≠ ⊤ := by
    rw [lintegral_tsum fun k => (hm k).aemeasurable]
    have e : ∀ k, ∫⁻ x, ENNReal.ofReal (lam k ^ (-α) * x k ^ 2) ∂mu
        = ENNReal.ofReal (lam k ^ (-α) * (1 / (2 * lam k))) := by
      intro k
      have h0 : 0 ≤ lam k ^ (-α) := Real.rpow_nonneg (lam_pos k).le _
      simp_rw [ENNReal.ofReal_mul h0]
      rw [lintegral_const_mul _ (by fun_prop), sq_int]
    simp_rw [e]
    exact (summ α hα).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) h] with x hx
  have := ENNReal.summable_toReal hx.ne
  simpa [ENNReal.toReal_ofReal (hnn x _)] using this

lemma lap (k : ℤ × ℤ) : ∫ y, Real.exp (-(y^2)) ∂(gaussianReal 0 (stationaryVar k))
    = (Real.sqrt (1 + 1 / lam k))⁻¹ := by
  have hl := lam_pos k
  have hv : stationaryVar k ≠ 0 := by
    intro h
    have := svar k
    rw [h] at this
    have h2 : 0 < 1 / (2 * lam k) := by positivity
    rw [← this] at h2
    simp at h2
  rw [integral_gaussianReal_eq_integral_smul hv]
  have e : ∀ y : ℝ, gaussianPDFReal 0 (stationaryVar k) y • Real.exp (-(y^2))
      = (Real.sqrt (Real.pi / lam k))⁻¹ * Real.exp (-(lam k + 1) * y^2) := by
    intro y
    rw [gaussianPDFReal, svar, smul_eq_mul, mul_assoc, ← Real.exp_add]
    have h1 : 2 * Real.pi * (1 / (2 * lam k)) = Real.pi / lam k := by field_simp
    have h2 : -(y - 0) ^ 2 / (2 * (1 / (2 * lam k))) + -(y ^ 2) = -(lam k + 1) * y ^ 2 := by
      field_simp; ring
    rw [h1, h2]
  simp_rw [e]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
  congr 1
  have := Real.pi_pos
  field_simp

lemma lapS (s : Finset (ℤ × ℤ)) : ∫ x, Real.exp (-(∑ k ∈ s, x k ^ 2)) ∂mu
    = (Real.sqrt (∏ k ∈ s, (1 + 1 / lam k)))⁻¹ := by
  have h1 := Measure.infinitePi_map_restrict (μ := fun k => gaussianReal 0 (stationaryVar k)) (I := s)
  have h2 : ∫ x, Real.exp (-(∑ k ∈ s, x k ^ 2)) ∂mu
      = ∫ y, ∏ i : s, Real.exp (-(y i ^ 2)) ∂(Measure.pi fun i : s => gaussianReal 0 (stationaryVar i)) := by
    have hg : Measurable fun y : s → ℝ => ∏ i : s, Real.exp (-(y i ^ 2)) :=
      Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).pow_const 2).neg.exp
    rw [← h1, integral_map (by fun_prop) hg.aestronglyMeasurable]
    unfold mu
    congr 1
    funext x
    rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_coe_sort]
    rfl
  rw [h2, integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (i : s) (y : ℝ) => Real.exp (-(y^2)))]
  simp_rw [lap]
  rw [Finset.prod_inv_distrib, Finset.prod_coe_sort s (fun k => Real.sqrt (1 + 1 / lam k))]
  congr 1
  have : ∀ k, 0 ≤ 1 + 1 / lam k := fun k => by have := lam_pos k; positivity
  simp only [Real.sqrt_eq_rpow]
  exact Real.finset_prod_rpow s _ (fun k _ => this k) _

lemma big (M : ℝ) : ∃ s : Finset (ℤ × ℤ), M ≤ ∑ k ∈ s, 1 / lam k := by
  let B : ℕ → Finset (ℤ × ℤ) := fun j =>
    Finset.Ico ((2:ℤ)^j) (2^(j+1)) ×ˢ Finset.Ico ((2:ℤ)^j) (2^(j+1))
  have hB : ∀ j, (1/9 : ℝ) ≤ ∑ k ∈ B j, 1 / lam k := by
    intro j
    have hc : (B j).card = 2^j * 2^j := by
      have : ((2:ℤ)^(j+1) - 2^j).toNat = 2^j := by
        have : (2:ℤ)^(j+1) - 2^j = ((2^j : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
      simp only [B, Finset.card_product, Int.card_Ico, this]
    have hN : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have : ∀ k ∈ B j, 1 / (9 * ((2:ℝ)^j)^2) ≤ 1 / lam k := by
      intro k hk
      simp only [B, Finset.mem_product, Finset.mem_Ico] at hk
      obtain ⟨⟨a, b⟩, c, d⟩ := hk
      have f : ∀ z : ℤ, (2:ℤ)^j ≤ z → z < 2^(j+1) → (z:ℝ)^2 ≤ 4 * ((2:ℝ)^j)^2 := by
        intro z h1 h2
        have h1' : (2:ℝ)^j ≤ z := by exact_mod_cast h1
        have h2' : (z:ℝ) ≤ 2^(j+1) := by exact_mod_cast h2.le
        rw [pow_succ] at h2'
        nlinarith
      apply one_div_le_one_div_of_le (lam_pos k)
      have := f _ a b
      have := f _ c d
      unfold lam
      nlinarith
    have := Finset.card_nsmul_le_sum (B j) _ _ this
    rw [hc, nsmul_eq_mul] at this
    refine le_trans (le_of_eq ?_) this
    push_cast
    field_simp
  have hd : ∀ n, Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) B := by
    intro n i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro k hi hj
    simp only [B, Finset.mem_product, Finset.mem_Ico] at hi hj
    apply hij
    have h1 : (2:ℤ)^i < 2^(j+1) := lt_of_le_of_lt hi.1.1 hj.1.2
    have h2 : (2:ℤ)^j < 2^(i+1) := lt_of_le_of_lt hj.1.1 hi.1.2
    rw [pow_lt_pow_iff_right₀ (by norm_num)] at h1 h2
    omega
  obtain ⟨n, hn⟩ := exists_nat_ge (9 * M)
  refine ⟨(Finset.range n).biUnion B, ?_⟩
  rw [Finset.sum_biUnion (hd n)]
  have := Finset.card_nsmul_le_sum (Finset.range n) _ _ (fun j _ => hB j)
  rw [Finset.card_range, nsmul_eq_mul] at this
  linarith

lemma part3 : ∀ᵐ x ∂mu, ¬ Summable fun k => x k ^ 2 := by
  have : IsProbabilityMeasure mu := by unfold mu; infer_instance
  set F : (ℤ × ℤ → ℝ) → ENNReal := fun x => ⨅ s : Finset (ℤ × ℤ), ENNReal.ofReal (Real.exp (-(∑ k ∈ s, x k ^ 2)))
    with hF
  have hm : Measurable F := Measurable.iInf fun s => by fun_prop
  have h0 : ∫⁻ x, F x ∂mu = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    rw [zero_add]
    obtain ⟨s, hs⟩ := big (((ε:ℝ)⁻¹)^2)
    have hi : Integrable (fun x : ℤ × ℤ → ℝ => Real.exp (-(∑ k ∈ s, x k ^ 2))) mu := by
      have hg : Measurable fun x : ℤ × ℤ → ℝ => Real.exp (-(∑ k ∈ s, x k ^ 2)) :=
        (Finset.measurable_sum s fun k _ => (measurable_pi_apply k).pow_const 2).neg.exp
      refine Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∫⁻ x, F x ∂mu ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-(∑ k ∈ s, x k ^ 2))) ∂mu :=
          lintegral_mono fun x => iInf_le _ s
      _ = ENNReal.ofReal (Real.sqrt (∏ k ∈ s, (1 + 1 / lam k)))⁻¹ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le), lapS]
      _ ≤ ε := by
          rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
          have hε' : (0:ℝ) < ε := by exact_mod_cast hε
          apply inv_le_of_inv_le₀ hε'
          apply Real.le_sqrt_of_sq_le
          refine le_trans hs (le_trans (le_add_of_nonneg_left zero_le_one) ?_)
          have key : ∀ t : Finset (ℤ × ℤ), 1 + ∑ k ∈ t, 1 / lam k ≤ ∏ k ∈ t, (1 + 1 / lam k) := by
            intro t
            classical
            induction t using Finset.induction with
            | empty => simp
            | insert a t ha ih =>
              rw [Finset.sum_insert ha, Finset.prod_insert ha]
              have h1 : 0 ≤ 1 / lam a := by have := lam_pos a; positivity
              have h2 : 0 ≤ ∑ k ∈ t, 1 / lam k :=
                Finset.sum_nonneg fun k _ => by have := lam_pos k; positivity
              nlinarith [mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one h1), mul_nonneg h1 h2]
          exact key s
  filter_upwards [(lintegral_eq_zero_iff hm).mp h0] with x hx hs
  have h1 : ENNReal.ofReal (Real.exp (-(∑' k, x k ^ 2))) ≤ F x := by
    refine le_iInf fun s => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_))
    exact hs.sum_le_tsum s fun _ _ => sq_nonneg _
  rw [hx] at h1
  simp only [Pi.zero_apply, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  exact absurd h1 (not_le.mpr (Real.exp_pos _))

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_303892.main :=
  ⟨OMA_H_S.part1, OMA_H_S.part2, OMA_H_S.part3⟩
