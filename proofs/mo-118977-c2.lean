import OMAStatements.S_mo_118977_c2
import Mathlib

namespace W118977
open OMA.S_mo_118977_c2 MeasureTheory

lemma torus_cont : Continuous torus := by
  unfold torus
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma w_mem : (!![0, 1; -1, 0] : M) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by simp [Matrix.det_fin_two]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma unit_conj (y : ℝ) : Complex.exp (Complex.I * y) * (starRingEnd ℂ) (Complex.exp (Complex.I * y)) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I]; simp

lemma torus_mem (x : ℝ) : torus x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have k1 := unit_conj x
  have k2 := unit_conj (-x)
  push_cast at k2
  rw [mul_neg] at k2
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [torus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, mul_comm, k1, k2]
  · simp [torus, Matrix.det_fin_two, ← Complex.exp_add]

lemma even_g (f : M → ℝ) (hf : ClassFn f) (x : ℝ) : f (torus (-x)) = f (torus x) := by
  have hw := w_mem
  have hwi : (!![0, -1; 1, 0] : M) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by simp [Matrix.det_fin_two]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hwD := Submonoid.mul_mem _ hw (torus_mem x)
  have := hf _ hwD _ hwi
  have e1 : (!![0, 1; -1, 0] : M) * torus x * !![0, -1; 1, 0] = torus (-x) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [torus, Matrix.mul_apply, Fin.sum_univ_two]
  have e2 : (!![0, -1; 1, 0] : M) * ((!![0, 1; -1, 0] : M) * torus x) = torus x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [torus, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e1, e2] at this
  exact this

lemma logFn_eq (f : M → ℝ) : logFn f = Set.indicator (Set.Ioc (-Real.pi) Real.pi) (fun x => f (torus x)) := by
  ext x; simp [logFn, Set.indicator]

lemma integ (f : M → ℝ) (hf : Continuous f) (t : ℝ) :
    Integrable (fun x => Real.exp (t * x) * logFn f x) := by
  have e : (fun x => Real.exp (t * x) * logFn f x) =
      Set.indicator (Set.Ioc (-Real.pi) Real.pi) (fun x => Real.exp (t * x) * f (torus x)) := by
    ext x; simp [logFn, Set.indicator]
  rw [e, integrable_indicator_iff measurableSet_Ioc]
  have hc : Continuous (fun x => Real.exp (t * x) * f (torus x)) := by
    exact (by fun_prop : Continuous fun x : ℝ => Real.exp (t * x)).mul (hf.comp torus_cont)
  exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

theorem solution_aux : type_of% @OMA.S_mo_118977_c2.main := by
  intro f hf hcl hpos b
  have hg : Continuous (fun x => f (torus x)) := hf.comp torus_cont
  have hnn : ∀ x, 0 ≤ logFn f x := fun x => by unfold logFn; split_ifs <;> simp [hpos]
  constructor
  · intro hs
    refine ⟨∫ x, logFn f x, fun t ht => ?_⟩
    unfold laplace
    rw [← integral_mul_const]
    refine integral_mono (integ f hf t) ((integ f hf 0).congr ?_ |>.mul_const _) fun x => ?_
    · exact Filter.Eventually.of_forall fun x => by simp
    · by_cases hx : logFn f x = 0
      · simp [hx]
      · have hx' := hs hx
        have : t * x ≤ b * t := by nlinarith [hx'.2]
        rw [mul_comm (logFn f x)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 this) (hnn x)
  · rintro ⟨C, hC⟩ x hx
    by_contra hout
    have hxI : x ∈ Set.Ioc (-Real.pi) Real.pi := by
      by_contra h; exact hx (by simp [logFn, h])
    have hfx : 0 < f (torus x) := by
      have : logFn f x = f (torus x) := by simp [logFn, hxI]
      exact lt_of_le_of_ne (hpos _) (fun h => hx (this.trans h.symm))
    -- a point y in (b, π] with f (torus y) > 0
    obtain ⟨y, hyb, hyI, hfy⟩ : ∃ y, b < y ∧ y ∈ Set.Ioc (-Real.pi) Real.pi ∧ 0 < f (torus y) := by
      by_cases hbx : b < x
      · exact ⟨x, hbx, hxI, hfx⟩
      · have hbx' : x ≤ b := not_lt.1 hbx
        have h1 : x < -b := by
          by_contra h2; exact hout ⟨by linarith, by linarith⟩
        refine ⟨-x, by linarith, ⟨by linarith [Real.pi_pos], by linarith [hxI.1]⟩, ?_⟩
        rw [even_g f hcl]; exact hfx
    -- continuity gives an interval [y - δ, y] where f (torus ·) ≥ c
    set c := f (torus y) / 2 with hc
    have hc0 : 0 < c := by linarith
    have hev : ∀ᶠ z in nhds y, c < f (torus z) :=
      (hg.continuousAt).eventually (lt_mem_nhds (by linarith))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set δ := min (ε / 2) (min ((y - b) / 2) ((y + Real.pi) / 2)) with hδ
    have hδ0 : 0 < δ := by
      have := hyI.1
      simp only [hδ, lt_min_iff]; refine ⟨by linarith, by linarith, by linarith⟩
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ (y - b) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ3 : δ ≤ (y + Real.pi) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hyI1 := hyI.1
    have hyI2 := hyI.2
    have lower : ∀ t, 0 ≤ t → δ * c * Real.exp (t * (y - δ)) ≤ laplace (logFn f) t := by
      intro t ht
      unfold laplace
      have hsub : ∀ z ∈ Set.Icc (y - δ) y, c * Real.exp (t * (y - δ)) ≤ Real.exp (t * z) * logFn f z := by
        intro z hz
        have hzI : z ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have hd : dist z y < ε := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]
        have h1 : c < logFn f z := by simp only [logFn, hzI, if_true]; exact hball hd
        have h2 : Real.exp (t * (y - δ)) ≤ Real.exp (t * z) :=
          Real.exp_le_exp.2 (by nlinarith [hz.1])
        rw [mul_comm c]
        exact mul_le_mul h2 h1.le hc0.le (Real.exp_pos _).le
      calc δ * c * Real.exp (t * (y - δ))
          = volume.real (Set.Icc (y - δ) y) • (c * Real.exp (t * (y - δ))) := by
            rw [smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
            ring
        _ ≤ ∫ z in Set.Icc (y - δ) y, Real.exp (t * z) * logFn f z :=
            setIntegral_ge_of_const_le measurableSet_Icc (by simp [Real.volume_Icc]) hsub
              (integ f hf t).integrableOn
        _ ≤ ∫ z, Real.exp (t * z) * logFn f z :=
            setIntegral_le_integral (integ f hf t)
              (Filter.Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le (hnn z))
    -- growth comparison
    have key : ∀ t, 0 ≤ t → δ * c * Real.exp (t * (y - δ - b)) ≤ C := by
      intro t ht
      have h := (lower t ht).trans (hC t ht)
      have e : Real.exp (t * (y - δ)) = Real.exp (t * (y - δ - b)) * Real.exp (b * t) := by
        rw [← Real.exp_add]; ring_nf
      rw [e, ← mul_assoc] at h
      exact le_of_mul_le_mul_right h (Real.exp_pos _)
    have ha : 0 < y - δ - b := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ C / (δ * c) < t * (y - δ - b) := by
      refine ⟨(|C / (δ * c)| + 1) / (y - δ - b), by positivity, ?_⟩
      rw [div_mul_cancel₀ _ ha.ne']; linarith [le_abs_self (C / (δ * c))]
    have h1 := key t ht.1
    have h2 : t * (y - δ - b) < Real.exp (t * (y - δ - b)) := by
      linarith [Real.add_one_le_exp (t * (y - δ - b))]
    have hdc : 0 < δ * c := mul_pos hδ0 hc0
    rw [div_lt_iff₀ hdc] at ht
    nlinarith [ht.2, h2, hdc]

end W118977

theorem OMA.solution : type_of% @OMA.S_mo_118977_c2.main := W118977.solution_aux
