import OMAStatements.S_mo_385186_c2
import Mathlib

namespace P385186

open MeasureTheory UnitAddTorus OMA.S_mo_385186_c2
open scoped ComplexConjugate

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma weak_iff (g u : T2 → ℝ) (hg : MemLp g 2) :
    IsWeakSolution g u ↔ ∀ k, (lapEigenvalue k : ℂ) * mFourierCoeff (fun x => (u x : ℂ)) k
      = mFourierCoeff (fun x => (g x : ℂ)) k - if k = 0 then 1 else 0 := by
  have hgi : Integrable g := hg.integrable (by norm_num)
  have hone : ∀ k : Fin 2 → ℤ, ∫ x : T2, mFourier k x = if k = 0 then 1 else 0 := by
    intro k
    have := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) 0 k
    simp only [ContinuousMap.inner_toLp, mFourier_zero] at this
    simpa [eq_comm] using this
  have key : ∀ k : Fin 2 → ℤ,
      ((∫ x, (u x : ℂ) * ((lapEigenvalue (-k) : ℂ) * mFourier (-k) x)
        = ∫ x, ((g x - 1 : ℝ) : ℂ) * mFourier (-k) x) ↔
      (lapEigenvalue k : ℂ) * mFourierCoeff (fun x => (u x : ℂ)) k
      = mFourierCoeff (fun x => (g x : ℂ)) k - if k = 0 then 1 else 0) := by
    intro k
    have h1 : ∫ x, (u x : ℂ) * ((lapEigenvalue (-k) : ℂ) * mFourier (-k) x)
        = (lapEigenvalue k : ℂ) * mFourierCoeff (fun x => (u x : ℂ)) k := by
      rw [mFourierCoeff, ← integral_const_mul]
      congr 1; ext x
      simp only [lapEigenvalue, Pi.neg_apply, smul_eq_mul]
      push_cast; ring
    have h2 : ∫ x, ((g x - 1 : ℝ) : ℂ) * mFourier (-k) x
        = mFourierCoeff (fun x => (g x : ℂ)) k - if k = 0 then 1 else 0 := by
      have e : (if k = 0 then (1:ℂ) else 0) = ∫ x : T2, mFourier (-k) x := by
        rw [hone]; simp
      rw [e, mFourierCoeff, ← integral_sub]
      · congr 1; ext x
        simp only [smul_eq_mul]
        push_cast; ring
      · have := hgi.ofReal (𝕜 := ℂ)
        refine (this.bdd_mul (c := 1) (mFourier (-k)).continuous.aestronglyMeasurable ?_)
        exact Filter.Eventually.of_forall fun x => by
          simpa [mFourier_norm] using (mFourier (-k)).norm_coe_le_norm x
      · exact (mFourier (-k)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [h1, h2]
  constructor
  · intro h k; exact (key k).1 (h (-k))
  · intro h k
    have := (key (-k)).2 (h (-k))
    simpa using this

lemma coeff_zero (u : T2 → ℝ) : mFourierCoeff (fun x => (u x : ℂ)) 0 = ((∫ x, u x : ℝ) : ℂ) := by
  have h := integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure T2)) (f := u)
  refine Eq.trans ?_ h
  simp [mFourierCoeff, mFourier_zero]

lemma eig_zero : lapEigenvalue 0 = 0 := by simp [lapEigenvalue]

lemma eig_lower (k : Fin 2 → ℤ) : ‖k‖ ^ 2 ≤ |lapEigenvalue k| := by
  have h1 : ‖k‖ ^ 2 ≤ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
    obtain ⟨i, hi⟩ := (Finite.exists_max fun i => ‖k i‖)
    have : ‖k‖ = ‖k i‖ :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi) (norm_le_pi_norm k i)
    rw [this, Int.norm_eq_abs, sq_abs]
    fin_cases i
    · simp; positivity
    · simp; positivity
  have h2 : (1:ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h3 : (0:ℝ) ≤ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by positivity
  rw [lapEigenvalue, abs_neg, abs_of_nonneg (by positivity)]
  nlinarith

lemma eig_ne {k : Fin 2 → ℤ} (hk : k ≠ 0) : lapEigenvalue k ≠ 0 := by
  have h := eig_lower k
  have : 0 < ‖k‖ := norm_pos_iff.2 hk
  intro h0
  rw [h0, abs_zero] at h
  nlinarith [pow_pos this 2]

lemma coeff_ae {p q : T2 → ℂ} (h : p =ᵐ[volume] q) (k : Fin 2 → ℤ) :
    mFourierCoeff p k = mFourierCoeff q k :=
  integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])

lemma ae_of_coeff {p q : T2 → ℂ} (hp : MemLp p 2) (hq : MemLp q 2)
    (h : ∀ k, mFourierCoeff p k = mFourierCoeff q k) : p =ᵐ[volume] q := by
  have : hp.toLp p = hq.toLp q := by
    have h1 := hasSum_mFourier_series_L2 (hp.toLp p)
    have h2 := hasSum_mFourier_series_L2 (hq.toLp q)
    refine h1.unique ?_
    convert h2 using 2 with k
    rw [coeff_ae hp.coeFn_toLp, coeff_ae hq.coeFn_toLp, h]
  exact hp.coeFn_toLp.symm.trans ((Filter.EventuallyEq.of_eq (by rw [this])).trans hq.coeFn_toLp)

lemma coeff_conj (g : T2 → ℝ) (k : Fin 2 → ℤ) :
    mFourierCoeff (fun x => (g x : ℂ)) (-k) = conj (mFourierCoeff (fun x => (g x : ℂ)) k) := by
  rw [mFourierCoeff, mFourierCoeff, ← integral_conj]
  congr 1; ext x
  simp [mFourier_neg]

/-- A continuous function with prescribed absolutely summable coefficients. -/
lemma exists_cont (a : (Fin 2 → ℤ) → ℂ) (ha : Summable fun k => ‖a k‖)
    (hc : ∀ k, a (-k) = conj (a k)) :
    ∃ u : C(T2, ℝ), ∀ k, mFourierCoeff (fun x => (u x : ℂ)) k = a k := by
  have hs : Summable fun k => a k • (mFourier k : C(T2, ℂ)) :=
    Summable.of_norm (by simpa [norm_smul, mFourier_norm] using ha)
  obtain ⟨U, hU⟩ := hs
  have hreal : ∀ x, conj (U x) = U x := by
    intro x
    have h1 : HasSum (fun k => a k * mFourier k x) (U x) := by
      simpa using! (ContinuousMap.evalCLM ℂ x).hasSum hU
    have h2 : HasSum (fun k => conj (a k * mFourier k x)) (conj (U x)) := by
      simpa using! (Complex.conjCLE.toContinuousLinearMap).hasSum h1
    have h3 := (Equiv.neg (Fin 2 → ℤ)).hasSum_iff.2 h1
    refine h2.unique ?_
    convert h3 using 2 with k
    simp [hc, mFourier_neg]
  have hco : ∀ k, mFourierCoeff U k = a k := by
    intro k
    have h1 : HasSum (fun k => a k • mFourierLp 2 k) (ContinuousMap.toLp (E := ℂ) 2 volume ℂ U) := by
      simpa using! (ContinuousMap.toLp (E := ℂ) 2 volume ℂ).hasSum hU
    rw [← mFourierCoeff_toLp, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
    have h2 := (innerSL ℂ (mFourierBasis (d := Fin 2) k)).hasSum h1
    refine h2.unique ?_
    refine (hasSum_ite_eq k (a k)).congr_fun fun j => ?_
    have := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) k j
    simp only [innerSL_apply_apply, coe_mFourierBasis, inner_smul_right, this]
    by_cases hj : j = k
    · simp [hj]
    · simp [hj, Ne.symm hj]
  refine ⟨⟨fun x => (U x).re, by fun_prop⟩, fun k => ?_⟩
  rw [← hco k]
  congr 1; ext x
  exact Complex.conj_eq_iff_re.1 (hreal x)

lemma summable_sol (g : T2 → ℝ) (hg : MemLp g 2) :
    Summable fun k => ‖mFourierCoeff (fun x => (g x : ℂ)) k / (lapEigenvalue k : ℂ)‖ := by
  have hgc : MemLp (fun x => (g x : ℂ)) 2 := hg.ofReal
  have h1 : Summable fun k => ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2 := by
    have := (hasSum_sq_mFourierCoeff (hgc.toLp _)).summable
    simpa only [coeff_ae hgc.coeFn_toLp] using this
  have h2 := EisensteinSeries.summable_one_div_norm_rpow (k := 4) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (h1.add h2)
  by_cases hk : k = 0
  · subst hk; rw [eig_zero]; simp
  have hp : 0 < ‖k‖ := norm_pos_iff.2 hk
  have hl := eig_lower k
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have e : ‖k‖ ^ (-4:ℝ) = ((‖k‖ ^ 2)⁻¹) ^ 2 := by
    rw [Real.rpow_neg hp.le]; norm_cast; rw [inv_pow, ← pow_mul]
  rw [e]
  calc _ ≤ ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ * (‖k‖ ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]; gcongr
    _ ≤ _ := by
        nlinarith [sq_nonneg (‖mFourierCoeff (fun x => (g x : ℂ)) k‖ - (‖k‖ ^ 2)⁻¹),
          sq_nonneg (‖mFourierCoeff (fun x => (g x : ℂ)) k‖), sq_nonneg ((‖k‖ ^ 2)⁻¹)]

lemma exists_sol (g : T2 → ℝ) (hg : MemLp g 2) (h1 : ∫ x, g x = 1) :
    ∃ u : C(T2, ℝ), IsWeakSolution g u ∧ ∫ x, u x = 0 ∧
      ∀ v : T2 → ℝ, MemLp v 2 → IsWeakSolution g v → ∫ x, v x = 0 → v =ᵐ[volume] u := by
  obtain ⟨u, hu⟩ := exists_cont
    (fun k => mFourierCoeff (fun x => (g x : ℂ)) k / (lapEigenvalue k : ℂ)) (summable_sol g hg)
    (fun k => by
      have : lapEigenvalue (-k) = lapEigenvalue k := by simp [lapEigenvalue]
      simp only [coeff_conj, this, map_div₀, Complex.conj_ofReal])
  have hu0 : ∫ x, u x = 0 := by
    have := hu 0
    rw [coeff_zero, eig_zero] at this
    simpa using this
  refine ⟨u, (weak_iff g u hg).2 fun k => ?_, hu0, fun v hv hw hv0 => ?_⟩
  · rw [hu k]
    by_cases hk : k = 0
    · subst hk; rw [coeff_zero, h1, eig_zero]; simp
    · have : (lapEigenvalue k : ℂ) ≠ 0 := by exact_mod_cast eig_ne hk
      simp only [hk, if_false, sub_zero]
      field_simp
  · have hw' := (weak_iff g v hg).1 hw
    have huL : MemLp (fun x => (u x : ℂ)) 2 := by
      have hc : Continuous fun x => (u x : ℂ) := by fun_prop
      exact hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have := ae_of_coeff (p := fun x => (v x : ℂ)) hv.ofReal huL fun k => by
      by_cases hk : k = 0
      · subst hk; rw [coeff_zero, coeff_zero, hv0, hu0]
      · have h0 : (lapEigenvalue k : ℂ) ≠ 0 := by exact_mod_cast eig_ne hk
        have := hw' k
        simp only [hk, if_false, sub_zero] at this
        rw [hu k, ← this]; field_simp
    filter_upwards [this] with x hx
    exact_mod_cast hx

lemma cont_memLp (u : C(T2, ℝ)) : MemLp u 2 :=
  u.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end P385186

theorem OMA.solution : type_of% @OMA.S_mo_385186_c2.main := by
  intro g hg
  refine ⟨⟨?_, fun h => ?_⟩, P385186.exists_sol g hg⟩
  · rintro ⟨u, -, hu⟩
    have := (P385186.weak_iff g u hg).1 hu 0
    rw [P385186.coeff_zero g, P385186.eig_zero] at this
    simp only [Complex.ofReal_zero, zero_mul, if_true] at this
    exact_mod_cast (sub_eq_zero.1 this.symm)
  · obtain ⟨u, hu, -⟩ := P385186.exists_sol g hg h
    exact ⟨u, P385186.cont_memLp u, hu⟩
