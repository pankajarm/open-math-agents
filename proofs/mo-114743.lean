import OMAStatements.S_mo_114743
import Mathlib
-- Credit: @pankajarm

theorem x214w8_part1 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ : V → V → ℝ)
    (hσ_smulL : ∀ (t : ℝ) (u v : V), σ (t • u) v = t * σ u v)
    (hσ_skew : ∀ u v, σ v u = -σ u v)
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
    (W : V → A) (hW0 : W 0 = 1) (hWnorm : ∀ v : V, ‖W v‖ = 1)
    (hWeyl : ∀ u v : V, W u * W v = Complex.exp (-Complex.I * (σ u v : ℂ)) • W (u + v))
    (f g : V) (hh : ∃ h : V, σ (f - g) h ≠ 0) :
    1 ≤ ‖W f - W g‖ ∧ ‖W f - W g‖ ≤ 2 := by
  refine ⟨?_, ?_⟩
  swap
  · calc ‖W f - W g‖ ≤ ‖W f‖ + ‖W g‖ := norm_sub_le _ _
      _ = 2 := by rw [hWnorm, hWnorm]; norm_num
  obtain ⟨h, hd⟩ := hh
  set d := f - g with hd_def
  have hneg : ∀ u v, σ (-u) v = -σ u v := by
    intro u v; rw [← neg_one_smul ℝ u, hσ_smulL]; ring
  have hself : ∀ v, σ v v = 0 := by
    intro v; have := hσ_skew v v; linarith
  have hinv : ∀ v, W v * W (-v) = 1 := by
    intro v
    rw [hWeyl, add_neg_cancel, hW0, hσ_skew, hneg, hself]
    simp
  have hsmulR : ∀ (t : ℝ) u v, σ u (t • v) = t * σ u v := by
    intro t u v; rw [hσ_skew, hσ_smulL, hσ_skew v u]; ring
  -- W f = X * W g
  set c : ℂ := Complex.exp (Complex.I * (σ d g : ℂ)) with hc
  set X : A := c • W d with hX
  have hfX : W f = X * W g := by
    rw [hX, smul_mul_assoc, hWeyl, smul_smul, hc, ← Complex.exp_add, hd_def, sub_add_cancel]
    have : Complex.I * (σ (f - g) g : ℂ) + -Complex.I * (σ (f - g) g : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero, one_smul]
  have hX1 : ‖X - 1‖ ≤ ‖W f - W g‖ := by
    have : X - 1 = (W f - W g) * W (-g) := by
      rw [hfX, sub_mul, mul_assoc, hinv, mul_one]
    rw [this]
    calc ‖(W f - W g) * W (-g)‖ ≤ ‖W f - W g‖ * ‖W (-g)‖ := norm_mul_le _ _
      _ = ‖W f - W g‖ := by rw [hWnorm, mul_one]
  -- conjugation
  set t : ℝ := Real.pi / (2 * σ d h) with ht
  have hts : t * σ d h = Real.pi / 2 := by
    rw [ht]; field_simp
  have hs1 : σ (t • h) d = -(Real.pi / 2) := by
    rw [hσ_smulL, hσ_skew d h]; linarith
  have hs2 : σ d (t • h) = Real.pi / 2 := by
    rw [hsmulR]; exact hts
  have hcomm : W (t • h) * W d = -(W d * W (t • h)) := by
    rw [hWeyl, hWeyl, hs1, hs2, add_comm (t • h) d]
    have e1 : -Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = Real.pi / 2 * Complex.I := by
      push_cast; ring
    have e2 : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -Real.pi / 2 * Complex.I := by
      push_cast; ring
    rw [e1, e2, Complex.exp_pi_div_two_mul_I, Complex.exp_neg_pi_div_two_mul_I, neg_smul, neg_neg]
  have hconj : W (t • h) * (X - 1) * W (-(t • h)) = -(X + 1) := by
    rw [mul_sub, sub_mul, mul_one, hinv, hX, mul_smul_comm, hcomm, smul_neg, neg_mul,
      smul_mul_assoc, mul_assoc, hinv, mul_one]
    abel
  have hX2 : ‖X + 1‖ ≤ ‖X - 1‖ := by
    rw [← norm_neg, ← hconj]
    calc ‖W (t • h) * (X - 1) * W (-(t • h))‖
        ≤ ‖W (t • h) * (X - 1)‖ * ‖W (-(t • h))‖ := norm_mul_le _ _
      _ ≤ ‖W (t • h)‖ * ‖X - 1‖ * ‖W (-(t • h))‖ := by
          gcongr; exact norm_mul_le _ _
      _ = ‖X - 1‖ := by rw [hWnorm, hWnorm]; ring
  have h2 : ‖(X + 1) - (X - 1)‖ = 2 := by
    have : (X + 1) - (X - 1) = (2 : ℂ) • (1 : A) := by
      rw [two_smul]; abel
    rw [this, norm_smul, norm_one]; norm_num
  have h3 : ‖(X + 1) - (X - 1)‖ ≤ ‖X + 1‖ + ‖X - 1‖ := norm_sub_le _ _
  linarith

theorem x214w8_full {V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ : V → V → ℝ)
    (hσ_smulL : ∀ (t : ℝ) (u v : V), σ (t • u) v = t * σ u v)
    (hσ_skew : ∀ u v, σ v u = -σ u v)
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
    (W : V → A) (hW0 : W 0 = 1) (hWnorm : ∀ v : V, ‖W v‖ = 1)
    (hWeyl : ∀ u v : V, W u * W v = Complex.exp (-Complex.I * (σ u v : ℂ)) • W (u + v)) :
      (∀ f g : V, (∃ h : V, σ (f - g) h ≠ 0) → 1 ≤ ‖W f - W g‖ ∧ ‖W f - W g‖ ≤ 2) ∧
      (∀ (α : ℝ → V → V) (f : V),
        α 0 f = f →
        (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, |a| < ε ∧ ∃ h : V, σ (α a f - f) h ≠ 0) →
        ¬ ContinuousAt (fun a : ℝ => W (α a f)) 0) := by
  have P1 := x214w8_part1 σ hσ_smulL hσ_skew W hW0 hWnorm hWeyl
  refine ⟨P1, ?_⟩
  intro α f h0 hε hcont
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδ'⟩ := hcont 1 one_pos
  obtain ⟨a, ha, h, hh⟩ := hε δ hδ
  have hlt := hδ' (x := a) (by rw [Real.dist_eq, sub_zero]; exact ha)
  simp only [h0, dist_eq_norm] at hlt
  have := (P1 (α a f) f ⟨h, hh⟩).1
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_114743.main := by
  intro V _ _ σ _ hσ_smulL hσ_skew A _ _ _ W hW0 hWnorm hWeyl
  exact x214w8_full σ hσ_smulL hσ_skew W hW0 hWnorm hWeyl
