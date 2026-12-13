import OMAStatements.S_mo_453867
import Mathlib

-- Credit: @pankajarm

theorem x213w8_sin_lin (a b y : ℝ) :
    HasDerivAt (fun y : ℝ => Real.sin (a * (b - y))) (Real.cos (a * (b - y)) * (-a)) y := by
  have h : HasDerivAt (fun y : ℝ => a * (b - y)) (-a) y := by
    have := ((hasDerivAt_id y).const_sub b).const_mul a
    simpa using this
  exact h.sin

theorem x213w8_cos_lin (a b y : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos (a * (b - y))) (-Real.sin (a * (b - y)) * (-a)) y := by
  have h : HasDerivAt (fun y : ℝ => a * (b - y)) (-a) y := by
    have := ((hasDerivAt_id y).const_sub b).const_mul a
    simpa using this
  exact h.cos

theorem x213w8_sin_mul (a y : ℝ) :
    HasDerivAt (fun y : ℝ => Real.sin (a * y)) (Real.cos (a * y) * a) y := by
  have h : HasDerivAt (fun y : ℝ => a * y) a y := by
    simpa using (hasDerivAt_id y).const_mul a
  exact h.sin

theorem x213w8_cos_mul (a y : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos (a * y)) (-Real.sin (a * y) * a) y := by
  have h : HasDerivAt (fun y : ℝ => a * y) a y := by
    simpa using (hasDerivAt_id y).const_mul a
  exact h.cos

theorem x213w8_part1 (L lam x : ℝ) (hL : 0 < L) (hlam : 0 < lam) (hlt : lam < (Real.pi / L) ^ 2)
    (hx0 : 0 < x) (hxL : x < L) :
      let k := Real.sqrt lam
      let gL : ℝ → ℝ := fun y => -(Real.sin (k * y) * Real.sin (k * (L - x))) / (k * Real.sin (k * L))
      let gR : ℝ → ℝ := fun y => -(Real.sin (k * x) * Real.sin (k * (L - y))) / (k * Real.sin (k * L))
      let gL' : ℝ → ℝ := fun y => -(Real.cos (k * y) * Real.sin (k * (L - x))) / Real.sin (k * L)
      let gR' : ℝ → ℝ := fun y => (Real.sin (k * x) * Real.cos (k * (L - y))) / Real.sin (k * L)
      OMA.S_mo_453867.green1D L lam x 0 = 0 ∧
      OMA.S_mo_453867.green1D L lam x L = 0 ∧
      (∀ y ≤ x, OMA.S_mo_453867.green1D L lam x y = gL y) ∧
      (∀ y, x ≤ y → OMA.S_mo_453867.green1D L lam x y = gR y) ∧
      gL x = gR x ∧
      (∀ y, HasDerivAt gL (gL' y) y) ∧
      (∀ y, HasDerivAt gL' (-lam * gL y) y) ∧
      (∀ y, HasDerivAt gR (gR' y) y) ∧
      (∀ y, HasDerivAt gR' (-lam * gR y) y) ∧
      gR' x - gL' x = 1 := by
  intro k gL gR gL' gR'
  have hk : 0 < k := Real.sqrt_pos.2 hlam
  have hk2 : k ^ 2 = lam := Real.sq_sqrt hlam.le
  have hkL : k * L < Real.pi := by
    have h1 : k < Real.pi / L := by
      have := Real.sqrt_lt_sqrt hlam.le hlt
      rwa [Real.sqrt_sq (by positivity)] at this
    rwa [lt_div_iff₀ hL] at h1
  have hs : 0 < Real.sin (k * L) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hkL
  have hs' := hs.ne'
  have hk' := hk.ne'
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_453867.green1D, min_eq_right hx0.le]
  · simp [OMA.S_mo_453867.green1D, max_eq_right hxL.le]
  · intro y hy
    simp only [OMA.S_mo_453867.green1D, min_eq_right hy, max_eq_left hy, gL, k]
  · intro y hy
    simp only [OMA.S_mo_453867.green1D, min_eq_left hy, max_eq_right hy, gR, k]
  · intro y
    have h := (((x213w8_sin_mul k y).mul_const (Real.sin (k * (L - x)))).neg).div_const
      (k * Real.sin (k * L))
    refine h.congr_deriv ?_
    simp only [gL']
    field_simp
  · intro y
    have h := (((x213w8_cos_mul k y).mul_const (Real.sin (k * (L - x)))).neg).div_const
      (Real.sin (k * L))
    refine h.congr_deriv ?_
    simp only [gL]
    rw [← hk2]
    field_simp
  · intro y
    have h := (((x213w8_sin_lin k L y).const_mul (Real.sin (k * x))).neg).div_const
      (k * Real.sin (k * L))
    refine h.congr_deriv ?_
    simp only [gR']
    field_simp
  · intro y
    have h := (((x213w8_cos_lin k L y).const_mul (Real.sin (k * x)))).div_const
      (Real.sin (k * L))
    refine h.congr_deriv ?_
    simp only [gR]
    rw [← hk2]
    field_simp
  · simp only [gR', gL']
    rw [div_sub_div_same, div_eq_one_iff_eq hs']
    have : k * L = k * x + k * (L - x) := by ring
    rw [this, Real.sin_add]
    ring

theorem x213w8_part2 (L x : ℝ) (hL : 0 < L) (hx0 : 0 < x) (hxL : x < L) :
      ¬ ∃ (g : ℝ → ℝ), ∀ (φ φ' φ'' : ℝ → ℝ),
        (∀ y, HasDerivAt φ (φ' y) y) →
        (∀ y, HasDerivAt φ' (φ'' y) y) →
        φ 0 = 0 → φ L = 0 →
        (∫ y in (0 : ℝ)..L, g y * (φ'' y + (Real.pi / L) ^ 2 * φ y)) = φ x := by
  rintro ⟨g, hg⟩
  have h := hg (fun y => Real.sin (Real.pi / L * y)) (fun y => Real.cos (Real.pi / L * y) * (Real.pi / L))
    (fun y => -Real.sin (Real.pi / L * y) * (Real.pi / L) * (Real.pi / L))
    (fun y => x213w8_sin_mul _ y) (fun y => (x213w8_cos_mul _ y).mul_const _)
    (by simp) (by simp [div_mul_cancel₀ _ hL.ne'])
  have hz : (fun y => g y * (-Real.sin (Real.pi / L * y) * (Real.pi / L) * (Real.pi / L) +
      (Real.pi / L) ^ 2 * Real.sin (Real.pi / L * y))) = fun _ => 0 := by
    funext y; ring
  simp only [hz, intervalIntegral.integral_zero] at h
  have hpos : 0 < Real.sin (Real.pi / L * x) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
    exact mul_lt_mul_of_pos_left hxL Real.pi_pos
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_453867.main :=
  ⟨fun L lam x hL hlam hlt hx0 hxL => x213w8_part1 L lam x hL hlam hlt hx0 hxL,
   fun L x hL hx0 hxL => x213w8_part2 L x hL hx0 hxL⟩
