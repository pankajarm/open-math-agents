import OMAStatements.S_mo_364681
import Mathlib

-- Credit: @pankajarm

theorem x213w8_const_pos (f : ℝ → ℝ) (hf : ∀ r : ℝ, 0 < r → HasDerivAt f 0 r) :
    ∃ a, ∀ r : ℝ, 0 < r → f r = a := by
  have h := (isOpen_Ioi (a := (0 : ℝ))).exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected
    (fun r hr => (hf r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hf r hr).deriv)
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun r hr => ha r hr⟩

theorem x213w8_inv_deriv (K : ℝ) (s : ℝ) (hs : s ≠ 0) :
    HasDerivAt (fun r : ℝ => K * r⁻¹) (K * (-(s ^ 2)⁻¹)) s :=
  (hasDerivAt_inv hs).const_mul K

theorem x213w8_inv2_deriv (K : ℝ) (s : ℝ) (hs : s ≠ 0) :
    HasDerivAt (fun r : ℝ => K * (-(r ^ 2)⁻¹)) (K * (-(-(2 * s) / (s ^ 2) ^ 2))) s := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have h2 := h1.inv (pow_ne_zero 2 hs)
  exact (h2.neg).const_mul K

theorem x213w8_part1 (r₁ r₂ c₁ c₂ : ℝ) (h1 : 0 < r₁) (h12 : r₁ < r₂) (hc : c₂ < c₁) :
    let Φ := OMA.S_mo_364681.radialPotential r₁ r₂ c₁ c₂
    Φ r₁ = c₁ ∧ Φ r₂ = c₂ ∧ (∀ r : ℝ, 0 < r → deriv Φ r < 0) ∧
      (∀ r : ℝ, 0 < r → deriv (deriv Φ) r + (2 / r) * deriv Φ r = 0) := by
  intro Φ
  have hd : r₂ - r₁ ≠ 0 := by linarith
  set A := (c₂ * r₂ - c₁ * r₁) / (r₂ - r₁)
  set K := (c₁ - c₂) * r₁ * r₂ / (r₂ - r₁)
  have hK : 0 < K := by
    apply div_pos _ (by linarith)
    apply mul_pos (mul_pos (by linarith) h1) (by linarith)
  have hΦ : Φ = fun r => A + K * r⁻¹ := by
    funext r
    simp only [Φ, OMA.S_mo_364681.radialPotential, A, K]
    congr 1
    rw [← div_div, div_eq_mul_inv]
  have hD : ∀ s : ℝ, s ≠ 0 → deriv Φ s = K * (-(s ^ 2)⁻¹) := by
    intro s hs
    rw [hΦ]
    exact ((x213w8_inv_deriv K s hs).const_add A).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Φ, OMA.S_mo_364681.radialPotential]
    field_simp
    ring
  · simp only [Φ, OMA.S_mo_364681.radialPotential]
    have : r₂ ≠ 0 := by linarith
    field_simp
    ring
  · intro r hr
    rw [hD r hr.ne']
    have : 0 < (r ^ 2)⁻¹ := by positivity
    nlinarith
  · intro r hr
    have hev : deriv Φ =ᶠ[nhds r] fun s => K * (-(s ^ 2)⁻¹) := by
      filter_upwards [lt_mem_nhds hr] with s hs
      exact hD s hs.ne'
    rw [hev.deriv_eq, (x213w8_inv2_deriv K r hr.ne').deriv, hD r hr.ne']
    field_simp
    ring

theorem x213w8_part2 (r₁ r₂ : ℝ) (h1 : 0 < r₁) (h12 : r₁ < r₂) (w : ℝ → ℝ)
    (hw : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ w r)
    (hw' : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ (deriv w) r)
    (hode : ∀ r : ℝ, 0 < r → deriv (deriv w) r + (2 / r) * deriv w r = 0)
    (hw1 : w r₁ = 0) (hw2 : w r₂ = 0) : ∀ r : ℝ, 0 < r → w r = 0 := by
  obtain ⟨C, hC⟩ := x213w8_const_pos (fun r => r ^ 2 * deriv w r) (by
    intro r hr
    have h := ((hasDerivAt_pow 2 r).mul (hw' r hr).hasDerivAt)
    refine h.congr_deriv ?_
    have := hode r hr
    field_simp at this
    linear_combination r * this)
  obtain ⟨D, hD⟩ := x213w8_const_pos (fun r => w r + C * r⁻¹) (by
    intro r hr
    have h := (hw r hr).hasDerivAt.add ((hasDerivAt_inv hr.ne').const_mul C)
    refine h.congr_deriv ?_
    have := hC r hr
    rw [← this]
    field_simp
    ring)
  have e1 := hD r₁ h1
  have e2 := hD r₂ (by linarith)
  simp only [hw1, hw2, zero_add] at e1 e2
  have hC0 : C = 0 := by
    have : C * r₁⁻¹ = C * r₂⁻¹ := by rw [e1, e2]
    rcases mul_eq_mul_left_iff.1 this with h | h
    · exfalso
      have := inv_lt_inv₀ (by linarith) h1 |>.2 h12
      linarith
    · exact h
  intro r hr
  have := hD r hr
  simp only [hC0, zero_mul, add_zero] at this e1
  rw [this, ← e1]

theorem OMA.solution : type_of% @OMA.S_mo_364681.main := by
  intro r₁ r₂ c₁ c₂ h1 h12 hc
  exact ⟨x213w8_part1 r₁ r₂ c₁ c₂ h1 h12 hc,
    fun w hw hw' hode hw1 hw2 => x213w8_part2 r₁ r₂ h1 h12 w hw hw' hode hw1 hw2⟩
