import OMAStatements.S_mo_163062
import Mathlib

theorem OMA.S_mo_163062.aux_quad (a d Q : ℝ) (hQ : 0 ≤ Q) :
    (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ a - t * d + t ^ 2 * Q) ↔
      (0 ≤ a ∧ d ≤ a + Q ∧ (0 < d → d < 2 * Q → d ^ 2 ≤ 4 * Q * a)) := by
  constructor
  · intro h
    have h0 := h 0 ⟨le_refl _, zero_le_one⟩
    have h1 := h 1 ⟨zero_le_one, le_refl _⟩
    refine ⟨by simpa using h0, by nlinarith, ?_⟩
    intro hd hd2
    have hQp : 0 < Q := by linarith
    have ht := h (d / (2 * Q)) ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    have e : a - d / (2 * Q) * d + (d / (2 * Q)) ^ 2 * Q = (4 * Q * a - d ^ 2) / (4 * Q) := by
      field_simp; ring
    rw [e] at ht
    have := (div_nonneg_iff.1 ht)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  · rintro ⟨ha, h1, h2⟩ t ⟨t0, t1⟩
    by_cases hd : d ≤ 0
    · nlinarith
    push Not at hd
    by_cases hd2 : d < 2 * Q
    · have := h2 hd hd2
      have hQp : 0 < Q := by linarith
      nlinarith [sq_nonneg (2 * t * Q - d)]
    · push Not at hd2
      have e1 : 0 ≤ (1 - t) * Q := mul_nonneg (sub_nonneg.2 t1) hQ
      have e2 : 0 ≤ (1 - t) * (d - (1 + t) * Q) := mul_nonneg (sub_nonneg.2 t1) (by nlinarith)
      nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_163062.main := by
  intro ι _ _ p q a b q₁₁ q₁₂ q₂₂ Q hQ C
  have hx : ∀ (v : ℝ × ℝ) (t : ℝ), 0 ≤ t →
      a + OMA.S_mo_163062.linearTerm b (t • v) + Q (t • v) -
        Real.sqrt (OMA.S_mo_163062.squaredLength (t • v)) =
      a - t * (Real.sqrt (OMA.S_mo_163062.squaredLength v) -
        OMA.S_mo_163062.linearTerm b v) + t ^ 2 * Q v := by
    intro v t ht
    have hs : OMA.S_mo_163062.squaredLength (t • v) =
        t ^ 2 * OMA.S_mo_163062.squaredLength v := by
      simp only [OMA.S_mo_163062.squaredLength, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hs, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    simp only [Q, OMA.S_mo_163062.linearTerm, OMA.S_mo_163062.quadraticTerm, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  constructor
  · intro h
    have key : ∀ i u, u ∈ Set.Icc (0 : ℝ) 1 → ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        0 ≤ a - t * (Real.sqrt (OMA.S_mo_163062.squaredLength
          (OMA.S_mo_163062.edgePoint (p i) (q i) u)) -
          OMA.S_mo_163062.linearTerm b (OMA.S_mo_163062.edgePoint (p i) (q i) u)) +
          t ^ 2 * Q (OMA.S_mo_163062.edgePoint (p i) (q i) u) := by
      intro i u hu t ht
      rw [← hx _ t ht.1]
      exact h _ ⟨i, u, t, hu, ht, rfl⟩
    obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
    refine ⟨((OMA.S_mo_163062.aux_quad _ _ _ (hQ _)).1 (key i0 0 ⟨le_refl _, zero_le_one⟩)).1,
      ?_⟩
    intro i u hu
    exact ((OMA.S_mo_163062.aux_quad _ _ _ (hQ _)).1 (key i u hu)).2
  · rintro ⟨ha, h⟩ x ⟨i, u, t, hu, ht, rfl⟩
    rw [hx _ t ht.1]
    exact (OMA.S_mo_163062.aux_quad _ _ _ (hQ _)).2 ⟨ha, h i u hu⟩ t ht
