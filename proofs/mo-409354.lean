import OMAStatements.S_mo_409354
import Mathlib.Tactic

lemma W5_409354_det (k r σ : ℝ) (lam : ℂ) :
    Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - OMA.S_mo_409354.jacobianAtZero k r σ) =
      (lam + 1) * (lam ^ 3 + (σ + 1 : ℂ) * lam ^ 2 + (σ * (1 + k - r) : ℂ) * lam + (σ * k : ℂ)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero,
    OMA.S_mo_409354.jacobianAtZero, Matrix.submatrix, Matrix.one_apply, Fin.succAbove]
  ring

lemma W5_409354_root (a2 a1 a0 : ℝ) (h2 : 0 < a2) (h0 : 0 < a0) (h : a2 * a1 < a0) :
    ∃ lam : ℂ, lam ^ 3 + (a2:ℂ) * lam ^ 2 + (a1:ℂ) * lam + (a0:ℂ) = 0 ∧ 0 < lam.re := by
  set M : ℝ := a2 + |a1| + a0 + 1 with hM
  have hM1 : 1 ≤ M := by have := abs_nonneg a1; linarith
  have hpM : (-M)^3 + a2 * (-M)^2 + a1 * (-M) + a0 ≤ 0 := by
    have e1 : -a1 * M ≤ |a1| * M := mul_le_mul_of_nonneg_right (neg_le_abs a1) (by linarith)
    have hMM : M ≤ M^2 := by nlinarith
    have e2 : |a1| * M ≤ |a1| * M^2 := mul_le_mul_of_nonneg_left hMM (abs_nonneg a1)
    have e3 : a0 ≤ a0 * M^2 := le_mul_of_one_le_right h0.le (by nlinarith)
    have e5 : -M^3 + a2 * M^2 + |a1| * M^2 + a0 * M^2 = -M^2 := by rw [hM]; ring
    nlinarith [sq_nonneg M]
  have hcont : ContinuousOn (fun x : ℝ => x^3 + a2 * x^2 + a1 * x + a0) (Set.Icc (-M) 0) := by
    fun_prop
  have hivt := intermediate_value_Icc (by linarith : -M ≤ 0) hcont
  have h0mem : (0:ℝ) ∈ Set.Icc ((-M)^3 + a2 * (-M)^2 + a1 * (-M) + a0)
      ((0:ℝ)^3 + a2 * 0^2 + a1 * 0 + a0) := ⟨hpM, by simp; linarith⟩
  obtain ⟨x0, ⟨hx0l, hx0r⟩, hroot⟩ := hivt h0mem
  simp only at hroot
  have hx0ne : x0 ≠ 0 := by
    rintro rfl
    simp at hroot
    linarith
  obtain ⟨c, rfl⟩ : ∃ c, x0 = -c := ⟨-x0, by ring⟩
  have hc : 0 < c := by
    rcases lt_or_eq_of_le hx0r with h' | h'
    · linarith
    · exact absurd h' hx0ne
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = a0 / c := ⟨_, rfl⟩
  have hγ : γ * c = a0 := by rw [hγdef]; exact div_mul_cancel₀ a0 hc.ne'
  have hγpos : 0 < γ := by rw [hγdef]; exact div_pos h0 hc
  have ha1 : a1 = γ + c * (a2 - c) := by
    apply mul_right_cancel₀ hc.ne'
    linear_combination (-1) * hroot - hγ
  have hβ : a2 - c < 0 := by
    have hid : (a2 * a1 - a0) * c = (a2 - c) * (a0 + c^2 * a2) := by
      rw [ha1]; linear_combination a2 * hγ
    by_contra hb
    push Not at hb
    have : 0 ≤ (a2 - c) * (a0 + c^2 * a2) := mul_nonneg hb (by positivity)
    have : (a2 * a1 - a0) * c < 0 := mul_neg_of_neg_of_pos (by linarith) hc
    linarith
  have ha1C : (a1:ℂ) = (γ:ℂ) + (c:ℂ) * ((a2:ℂ) - c) := by rw [ha1]; push_cast; ring
  have hγC : (γ:ℂ) * c = a0 := by exact_mod_cast hγ
  suffices hq : ∃ lam : ℂ, lam ^ 2 + ((a2:ℂ) - c) * lam + γ = 0 ∧ 0 < lam.re by
    obtain ⟨lam, hq, hre⟩ := hq
    refine ⟨lam, ?_, hre⟩
    linear_combination (lam + (c:ℂ)) * hq + lam * ha1C - hγC
  set D : ℝ := (a2 - c)^2 - 4 * γ with hD
  rcases le_or_gt 0 D with hD0 | hD0
  · refine ⟨(((-(a2 - c) + Real.sqrt D) / 2 : ℝ) : ℂ), ?_, ?_⟩
    · have hs := Real.sq_sqrt hD0
      have hqR : ((-(a2 - c) + Real.sqrt D) / 2)^2 + (a2 - c) * ((-(a2 - c) + Real.sqrt D) / 2)
          + γ = 0 := by
        linear_combination (1/4) * hs - (1/4) * hD
      exact_mod_cast hqR
    · rw [Complex.ofReal_re]
      have := Real.sqrt_nonneg D
      linarith
  · refine ⟨⟨-(a2 - c) / 2, Real.sqrt (-D) / 2⟩, ?_, ?_⟩
    · have hs := Real.sq_sqrt (show 0 ≤ -D by linarith)
      apply Complex.ext
      · simp [pow_two]
        linear_combination (-1/4) * hs + (1/4) * hD
      · simp [pow_two]
        ring
    · show 0 < -(a2 - c) / 2
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_409354.main := by
  intro k r σ hk hr hσ
  refine ⟨?_, W5_409354_det k r σ, ?_⟩
  · intro x X Y Z
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      subst h1
      have hY : Y = 0 := by linarith
      have hZ : Z = 0 := by linarith
      subst hY
      have : σ * (k * x) = 0 := by linarith
      have hx : x = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · rcases mul_eq_zero.mp h with h | h
          · linarith
          · exact h
      exact ⟨hx, rfl, rfl, hZ⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      simp
  · intro hcond
    have h2 : 0 < σ + 1 := by linarith
    have hineq : (σ + 1) * (σ * (1 + k - r)) < σ * k := by
      have e : k / (σ+1) * (σ+1) = k := div_mul_cancel₀ k h2.ne'
      have h3 := mul_lt_mul_of_pos_right hcond h2
      have h4 : (1 + k - r) * (σ + 1) < k := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left h4 hσ]
    obtain ⟨lam, hlam, hre⟩ := W5_409354_root (σ + 1) (σ * (1 + k - r)) (σ * k) h2
      (by positivity) hineq
    refine ⟨lam, ?_, hre⟩
    push_cast at hlam
    rw [W5_409354_det, hlam, mul_zero]
