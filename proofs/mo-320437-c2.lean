import OMAStatements.S_mo_320437_c2
import Mathlib

namespace P320437
open OMA.S_mo_320437_c2 Matrix

theorem diagcomm (z z' : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (h1 : M 0 1 = 0) (h2 : M 1 0 = 0) :
    diagonal ![z, z'] * M = M * diagonal ![z, z'] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, mul_comm]

theorem roots (s : Matrix (Fin 2) (Fin 2) ℂ) (hd : s.det = 1) :
    ∃ a b : ℂ, s 0 0 + s 1 1 = a + b ∧ a * b = 1 ∧ s 0 0 * s 1 1 - s 0 1 * s 1 0 = 1 := by
  rw [det_fin_two] at hd
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((s 0 0 + s 1 1) ^ 2 - 4) (n := 2) (by norm_num)
  exact ⟨(s 0 0 + s 1 1 + r) / 2, (s 0 0 + s 1 1 - r) / 2, by ring, by linear_combination -hr / 4, hd⟩

theorem diagz (s : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) (ht : s 0 0 + s 1 1 = a + b) (hab : a * b = 1)
    (hd : s 0 0 * s 1 1 - s 0 1 * s 1 0 = 1) (hne : a ≠ b) :
    ∃ g : GL (Fin 2) ℂ, s * g.1 = g.1 * diagonal ![a, b] := by
  have hne' : a - b ≠ 0 := sub_ne_zero.2 hne
  have h11 : s 1 1 = a + b - s 0 0 := by linear_combination ht
  rw [h11] at hd
  by_cases hb : s 0 1 = 0
  · by_cases hc : s 1 0 = 0
    · rw [hb] at hd
      have : (s 0 0 - a) * (s 0 0 - b) = 0 := by linear_combination -hd + hab
      rcases mul_eq_zero.1 this with h | h
      · refine ⟨1, ?_⟩
        have h0 : s 0 0 = a := by linear_combination h
        ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h11, hb, hc]
      · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two]), ?_⟩
        have h0 : s 0 0 = b := by linear_combination h
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [h0, h11, hb, hc, GeneralLinearGroup.mkOfDetNeZero, mul_apply, Fin.sum_univ_two]
    · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![s 0 0 - b, s 0 0 - a; s 1 0, s 1 0] ?_, ?_⟩
      · rw [det_fin_two_of]
        have : (s 0 0 - b) * s 1 0 - (s 0 0 - a) * s 1 0 = (a - b) * s 1 0 := by ring
        rw [this]; exact mul_ne_zero hne' hc
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [h11, GeneralLinearGroup.mkOfDetNeZero, mul_apply, Fin.sum_univ_two] <;>
          first | ring1 | linear_combination -hd + hab | linear_combination hd - hab
  · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![s 0 1, s 0 1; a - s 0 0, b - s 0 0] ?_, ?_⟩
    · rw [det_fin_two_of]
      have : s 0 1 * (b - s 0 0) - s 0 1 * (a - s 0 0) = -(a - b) * s 0 1 := by ring
      rw [this]; exact mul_ne_zero (neg_ne_zero.2 hne') hb
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [h11, GeneralLinearGroup.mkOfDetNeZero, mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination -hd + hab | linear_combination hd - hab

theorem levi_of {W : Type} [Group W] (φ : W →* GL (Fin 2) ℂ) (s : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : s ∈ centralizer φ) (h2 : s 0 0 + s 1 1 ≠ 2) (h2' : s 0 0 + s 1 1 ≠ -2) : FactorsThroughLevi φ := by
  obtain ⟨a, b, ht, hab, hd⟩ := roots s hs.1
  have hne : a ≠ b := by
    rintro rfl
    have : (a - 1) * (a + 1) = 0 := by linear_combination hab
    rcases mul_eq_zero.1 this with h | h
    · exact h2 (by linear_combination ht + 2 * h)
    · exact h2' (by linear_combination ht + 2 * h)
  obtain ⟨g, hg⟩ := diagz s a b ht hab hd hne
  have hg' : g⁻¹.1 * s = diagonal ![a, b] * g⁻¹.1 := by
    calc g⁻¹.1 * s = g⁻¹.1 * (s * g.1) * g⁻¹.1 := by
          rw [mul_assoc, mul_assoc, ← Units.val_mul g, mul_inv_cancel, Units.val_one, mul_one]
      _ = _ := by rw [hg, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  refine ⟨g, fun w => ?_⟩
  have hc : diagonal ![a, b] * (g⁻¹ * φ w * g).1 = (g⁻¹ * φ w * g).1 * diagonal ![a, b] := by
    simp only [Units.val_mul]
    rw [← mul_assoc, ← mul_assoc, ← hg', mul_assoc _ s, hs.2 w, mul_assoc _ g.1, ← hg]
    simp only [mul_assoc]
  generalize (g⁻¹ * φ w * g).1 = M at hc
  have e1 := congrFun (congrFun hc 0) 1
  have e2 := congrFun (congrFun hc 1) 0
  simp at e1 e2
  constructor
  · by_contra h
    exact hne (mul_right_cancel₀ h (by linear_combination e1))
  · by_contra h
    exact hne (mul_right_cancel₀ h (by linear_combination -e2))

theorem levi_of_joined {W : Type} [Group W] (φ : W →* GL (Fin 2) ℂ)
    (h : JoinedIn (centralizer φ) 1 (-1)) : FactorsThroughLevi φ := by
  by_contra hL
  have key : ∀ t, (h.somePath t) 0 0 + (h.somePath t) 1 1 = 2 ∨ (h.somePath t) 0 0 + (h.somePath t) 1 1 = -2 := by
    intro t
    by_contra hh
    push Not at hh
    exact hL (levi_of φ _ (h.somePath_mem t) hh.1 hh.2)
  have hcont : Continuous fun t => ((h.somePath t) 0 0 + (h.somePath t) 1 1).re := by
    have := h.somePath.continuous
    fun_prop
  have h0 : ((h.somePath 0) 0 0 + (h.somePath 0) 1 1).re = 2 := by simp; norm_num
  have h1 : ((h.somePath 1) 0 0 + (h.somePath 1) 1 1).re = -2 := by simp; norm_num
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨1, (by rw [h1]; norm_num : _ ≤ (0 : ℝ))⟩ ⟨0, by rw [h0]; norm_num⟩
  simp only at ht
  rcases key t with h | h <;> rw [h] at ht <;> norm_num at ht

theorem joined_of_levi {W : Type} [Group W] (φ : W →* GL (Fin 2) ℂ)
    (h : FactorsThroughLevi φ) : JoinedIn (centralizer φ) 1 (-1) := by
  obtain ⟨g, hg⟩ := h
  have hgg : g.1 * g⁻¹.1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hgg' : g⁻¹.1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
    g.1 * diagonal ![Complex.exp (Real.pi * t * Complex.I), Complex.exp (-(Real.pi * t * Complex.I))] * g⁻¹.1
  refine JoinedIn.ofLine (f := f) ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    have : Continuous fun t : ℝ => (diagonal ![Complex.exp (Real.pi * t * Complex.I), Complex.exp (-(Real.pi * t * Complex.I))] : Matrix (Fin 2) (Fin 2) ℂ) := by
      apply Continuous.matrix_diagonal
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    exact (continuous_const.mul this).mul continuous_const
  · have : (![1, 1] : Fin 2 → ℂ) = fun _ => 1 := by ext i; fin_cases i <;> rfl
    simp [f, this, hgg, -coe_units_inv]
  · have : (![-1, -1] : Fin 2 → ℂ) = fun _ => -1 := by ext i; fin_cases i <;> rfl
    have h3 : (diagonal (fun _ => -1) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
      rw [← diagonal_one, diagonal_neg]
    simp [f, Complex.exp_neg, Complex.exp_pi_mul_I, this, h3, hgg, -coe_units_inv]
  · rintro _ ⟨t, -, rfl⟩
    constructor
    · show (g.1 * _ * g⁻¹.1).det = 1
      rw [det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, hgg', det_one, one_mul, det_diagonal]
      simp [Fin.prod_univ_two, ← Complex.exp_add]
    · intro w
      have hc := diagcomm (Complex.exp (Real.pi * t * Complex.I)) (Complex.exp (-(Real.pi * t * Complex.I))) _ (hg w).1 (hg w).2
      simp only [Units.val_mul] at hc
      show g.1 * diagonal _ * g⁻¹.1 * (φ w).1 = (φ w).1 * (g.1 * diagonal _ * g⁻¹.1)
      generalize diagonal ![Complex.exp (Real.pi * t * Complex.I), Complex.exp (-(Real.pi * t * Complex.I))] = d at hc
      calc g.1 * d * g⁻¹.1 * (φ w).1 = g.1 * (d * (g⁻¹.1 * (φ w).1 * g.1)) * g⁻¹.1 := by
            simp only [mul_assoc, hgg, mul_one]
        _ = (g.1 * g⁻¹.1) * (φ w).1 * (g.1 * d * g⁻¹.1) := by rw [hc]; simp only [mul_assoc]
        _ = _ := by rw [hgg, one_mul]

theorem schur {W : Type} [Group W] (φ : W →* GL (Fin 2) ℂ) (h : ¬ HasInvariantLine φ) :
    centralizer φ = {1, -1} := by
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  swap
  · rintro (rfl | rfl)
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp [det_fin_two], by simp⟩
  intro hs
  obtain ⟨a, b, ht, hab, hd⟩ := roots s hs.1
  have hN : (s - a • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [det_fin_two]; simp
    linear_combination hd - a * ht - hab
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hN
  have hz : s - a • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    by_contra hne
    apply h
    refine ⟨v, hv0, fun w => ?_⟩
    have hu : (s - a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ((φ w).1 *ᵥ v) = 0 := by
      have : (s - a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (φ w).1 = (φ w).1 * (s - a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
        rw [sub_mul, mul_sub, hs.2 w]; simp
      rw [mulVec_mulVec, this, ← mulVec_mulVec, hv, mulVec_zero]
    generalize (φ w).1 *ᵥ v = u at hu
    generalize s - a • (1 : Matrix (Fin 2) (Fin 2) ℂ) = N at hu hv hne
    have hdet : v 0 * u 1 - v 1 * u 0 = 0 := by
      by_contra hD
      apply hne
      have key : ∀ i, N i 0 * v 0 + N i 1 * v 1 = 0 ∧ N i 0 * u 0 + N i 1 * u 1 = 0 := fun i => by
        have e1 := congrFun hv i
        have e2 := congrFun hu i
        simp [mulVec, dotProduct, Fin.sum_univ_two] at e1 e2
        exact ⟨e1, e2⟩
      ext i j
      obtain ⟨e1, e2⟩ := key i
      fin_cases j
      · show N i 0 = 0
        exact (mul_eq_zero.1 (by linear_combination u 1 * e1 - v 1 * e2 : N i 0 * (v 0 * u 1 - v 1 * u 0) = 0)).resolve_right hD
      · show N i 1 = 0
        exact (mul_eq_zero.1 (by linear_combination v 0 * e2 - u 0 * e1 : N i 1 * (v 0 * u 1 - v 1 * u 0) = 0)).resolve_right hD
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
      refine ⟨u 1 / v 1, ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp <;> linear_combination -hdet
    · refine ⟨u 0 / v 0, ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp <;> linear_combination hdet
  have hsa : s = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) := sub_eq_zero.1 hz
  have ha : (a - 1) * (a + 1) = 0 := by
    have h1 := hs.1
    rw [hsa, det_fin_two] at h1
    simp at h1
    linear_combination h1
  rcases mul_eq_zero.1 ha with h | h
  · left; rw [hsa, show a = 1 by linear_combination h, one_smul]
  · right; rw [hsa, show a = -1 by linear_combination h, neg_smul, one_smul]

end P320437

theorem OMA.solution : type_of% @OMA.S_mo_320437_c2.main := by
  intro W _ φ
  exact ⟨⟨P320437.levi_of_joined φ, P320437.joined_of_levi φ⟩, P320437.schur φ⟩
