import OMAStatements.S_mo_490271
import Mathlib

namespace OMA_H_S
open OMA.S_mo_490271

variable {n : ℕ}

lemma wedge_eq (a b : Fin n → Fin n → ℂ) :
    wedge a b = (∑ k, a k k) * (∑ l, b l l) - ∑ k, ∑ l, a k l * b l k := by
  unfold wedge
  rw [Finset.sum_mul_sum]
  simp [Finset.sum_sub_distrib]

lemma model_K (lam : ℝ) : IsKaehlerCurvature (modelCurvature n lam) := by
  constructor
  · intro i j k l
    unfold modelCurvature
    ring
  · intro i j k l
    unfold modelCurvature
    ring
  · intro i j k l
    unfold modelCurvature
    simp only [map_mul, map_add, map_div₀, apply_ite (starRingEnd ℂ), map_one, map_zero, Complex.conj_ofReal, map_natCast]
    simp only [eq_comm (a := j), eq_comm (a := l)]
    ring

lemma model_E (lam : ℝ) : IsEinstein lam (modelCurvature n lam) := by
  intro k l
  have h : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold ricci modelCurvature
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  by_cases hkl : k = l
  · subst hkl
    simp
    field_simp
  · simp [hkl, Ne.symm hkl]

noncomputable def D (lam : ℝ) (R : Fin n → Fin n → Fin n → Fin n → ℂ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, Complex.normSq (R i j k l - modelCurvature n lam i j k l)

lemma pair (lam : ℝ) (R : Fin n → Fin n → Fin n → Fin n → ℂ) (hK : IsKaehlerCurvature R) (hE : IsEinstein lam R) :
    ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * modelCurvature n lam j i l k = 2 * n * lam * (lam / (n+1) : ℂ) := by
  have h1 : ∑ i, ∑ k, R i i k k = n * (lam:ℂ) := by
    rw [Finset.sum_comm]
    have : ∀ k, ∑ i, R i i k k = (lam:ℂ) := fun k => by
      have := hE k k
      simpa [ricci] using this
    simp [this]
  have h2 : ∑ i, ∑ k, R i k k i = n * (lam:ℂ) := by
    rw [← h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    exact hK.symm_left i k k i
  have e : ∀ i j k l, R i j k l * modelCurvature n lam j i l k =
      (lam / (n+1) : ℂ) * ((if j = i then (if l = k then R i j k l else 0) else 0)
        + (if j = k then (if l = i then R i j k l else 0) else 0)) := by
    intro i j k l
    unfold modelCurvature
    split_ifs <;> first | ring | (exfalso; subst_vars; contradiction)
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h1, h2]
  ring

lemma key (lam : ℝ) (R : Fin n → Fin n → Fin n → Fin n → ℂ) (hn : 0 < n) (hK : IsKaehlerCurvature R) (hE : IsEinstein lam R) :
    2 * (n + 1) / n * c2 R - c1Sq R = (n+1)/n * D lam R := by
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hn1 : (n:ℝ) + 1 ≠ 0 := by positivity
  have hric : ricci R = fun k l => if k = l then (lam:ℂ) else 0 := by
    funext k l; exact hE k l
  have hw : wedge (ricci R) (ricci R) = ((lam^2 * n * (n-1) : ℝ) : ℂ) := by
    rw [wedge_eq, hric]
    simp [ite_mul, mul_ite]
    ring
  have htr : ∀ i j, ∑ k, R i j k k = if i = j then (lam:ℂ) else 0 := by
    intro i j
    rw [← hE i j]
    unfold ricci
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hK.symm_left i j k k, hK.symm_right k j i k]
  set S : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, Complex.normSq (R i j k l) with hS
  have hSC : ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * R j i l k = (S:ℂ) := by
    rw [hS]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← hK.conj_symm i j k l, Complex.mul_conj]
  have hsum : ∑ i, ∑ j, wedge (R i j) (R j i) = ((lam^2 * n - S : ℝ) : ℂ) := by
    simp only [wedge_eq, Finset.sum_sub_distrib, htr]
    rw [hSC]
    simp [ite_mul, mul_ite, eq_comm]
    ring
  have hMM := pair lam (modelCurvature n lam) (model_K lam) (model_E lam)
  have hRM := pair lam R hK hE
  have hMR : ∑ i, ∑ j, ∑ k, ∑ l, modelCurvature n lam i j k l * R j i l k = 2 * n * lam * (lam / (n+1) : ℂ) := by
    rw [← hRM, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hD : D lam R = S - 2 * n * lam * (lam / (n+1)) := by
    apply Complex.ofReal_injective
    have : ((D lam R : ℝ) : ℂ) = ∑ i, ∑ j, ∑ k, ∑ l, (R i j k l * R j i l k - R i j k l * modelCurvature n lam j i l k
        - modelCurvature n lam i j k l * R j i l k + modelCurvature n lam i j k l * modelCurvature n lam j i l k) := by
      unfold D
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [← Complex.mul_conj, map_sub, hK.conj_symm, (model_K lam).conj_symm]
      ring
    rw [this]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hSC, hRM, hMR, hMM]
    push_cast
    ring
  unfold c1Sq c2
  rw [hw, hsum, hD]
  have : (((lam^2 * n * (n-1) : ℝ) : ℂ) - ((lam^2 * n - S : ℝ) : ℂ)) / 2 = (((lam^2 * n * (n-1) - (lam^2 * n - S))/2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re, Complex.ofReal_re]
  field_simp
  ring

lemma D_nonneg (lam : ℝ) (R : Fin n → Fin n → Fin n → Fin n → ℂ) : 0 ≤ D lam R :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma D_zero (lam : ℝ) (R : Fin n → Fin n → Fin n → Fin n → ℂ) : D lam R = 0 ↔ R = modelCurvature n lam := by
  unfold D
  constructor
  · intro h
    funext i j k l
    have nn := Complex.normSq_nonneg
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nn _)] at h
    have h := h i (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nn _)] at h
    have h := h j (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => nn _)] at h
    have h := h k (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => nn _)] at h
    have h := h l (Finset.mem_univ _)
    exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 h)
  · rintro rfl
    simp

lemma point (lam : ℝ) (R : Fin n → Fin n → Fin n → Fin n → ℂ) (hn : 0 < n) (hK : IsKaehlerCurvature R) (hE : IsEinstein lam R) :
    c1Sq R ≤ 2 * (n + 1) / n * c2 R ∧ (c1Sq R = 2 * (n + 1) / n * c2 R ↔ R = modelCurvature n lam) := by
  have k := key lam R hn hK hE
  have hp : (0:ℝ) < (n+1)/n := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have h0 := mul_nonneg hp.le (D_nonneg lam R)
  refine ⟨by linarith, ?_⟩
  rw [← D_zero]
  constructor
  · intro h
    have : (n+1)/n * D lam R = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hp.ne'
  · intro h
    rw [h, mul_zero] at k
    linarith

end OMA_H_S

open OMA.S_mo_490271 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_490271.main := by
  refine ⟨fun n lam R hn hK hE => OMA_H_S.point lam R hn hK hE, ?_, fun n lam => ⟨OMA_H_S.model_K lam, OMA_H_S.model_E lam⟩, ?_⟩
  · intro n lam X _ _ _ _ vol _ _ R hn hK hE h1 h2
    have i1 : Integrable (fun x => c1Sq (R x)) vol := h1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun x => 2 * (n + 1) / n * c2 (R x)) vol :=
      (h2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
    have p := fun x => OMA_H_S.point lam (R x) hn (hK x) (hE x)
    rw [← integral_const_mul]
    refine ⟨integral_mono i1 i2 fun x => (p x).1, ?_⟩
    constructor
    · intro h x
      have hc : Continuous (fun x => 2 * (n + 1) / n * c2 (R x) - c1Sq (R x)) := (continuous_const.mul h2).sub h1
      have hz : ∫ x, (2 * (n + 1) / n * c2 (R x) - c1Sq (R x)) ∂vol = 0 := by
        rw [integral_sub i2 i1, h, sub_self]
      have := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.2 (p x).1) (i2.sub i1)).1 hz
      have := congrFun (Measure.eq_of_ae_eq this hc continuous_const) x
      simp at this
      exact (p x).2.1 (by linarith)
    · intro h
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => (p x).2.2 (h x))
  · refine ⟨fun i j k l => if i = j ∧ j = k ∧ k = l then (if i = 0 then 1 else -1) else 0, ?_, ?_⟩
    · constructor
      · intro i j k l
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
      · intro i j k l
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
      · intro i j k l
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
    · simp [c2, c1Sq, wedge, ricci, Fin.sum_univ_two]
      norm_num
