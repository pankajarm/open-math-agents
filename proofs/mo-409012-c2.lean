import OMAStatements.S_mo_409012_c2
import Mathlib

open Real OMA.S_mo_409012_c2

namespace P2_mo_409012

/-- `D u = 1 - h² cos²(ωu)`. -/
noncomputable def D (h ω u : ℝ) : ℝ := 1 - h^2 * cos (ω*u)^2

noncomputable def Dp (h ω u : ℝ) : ℝ := 2 * h^2 * ω * sin (ω*u) * cos (ω*u)

lemma hc_lt {h : ℝ} (hh : |h| < 1) (ω u : ℝ) : |h * cos (ω*u)| < 1 := by
  rw [abs_mul]
  calc |h| * |cos (ω*u)| ≤ |h| * 1 := by gcongr; exact abs_cos_le_one _
    _ < 1 := by linarith

lemma D_pos {h : ℝ} (hh : |h| < 1) (ω u : ℝ) : 0 < D h ω u := by
  have h1 := hc_lt hh ω u
  have : (h * cos (ω*u))^2 < 1 := by
    have := sq_abs (h * cos (ω*u)); nlinarith [abs_nonneg (h * cos (ω*u))]
  unfold D; nlinarith

lemma hasDerivAt_D (h ω u : ℝ) : HasDerivAt (D h ω) (Dp h ω u) u := by
  have h1 : HasDerivAt (fun u => cos (ω*u)) (-sin (ω*u) * ω) u := by
    simpa using ((hasDerivAt_id u).const_mul ω).cos
  have h2 := ((h1.pow 2).const_mul (h^2)).const_sub 1
  exact h2.congr_deriv (by unfold Dp; push_cast; ring)

noncomputable def s (h ω u : ℝ) : ℝ := √(D h ω u)

lemma s_pos {h : ℝ} (hh : |h| < 1) (ω u : ℝ) : 0 < s h ω u := Real.sqrt_pos.mpr (D_pos hh ω u)

lemma s_sq {h : ℝ} (hh : |h| < 1) (ω u : ℝ) : s h ω u ^ 2 = D h ω u :=
  Real.sq_sqrt (D_pos hh ω u).le

lemma hasDerivAt_s {h : ℝ} (hh : |h| < 1) (ω u : ℝ) :
    HasDerivAt (s h ω) (Dp h ω u / (2 * s h ω u)) u :=
  (hasDerivAt_D h ω u).sqrt (D_pos hh ω u).ne'

lemma hasDerivAt_Z {h : ℝ} (hh : |h| < 1) (ω u : ℝ) :
    HasDerivAt (Z h ω) (1 / s h ω u) u := by
  have hc : Continuous (fun t => 1 / √(1 - h^2 * cos (ω*t)^2)) := by
    refine Continuous.div continuous_const ?_ (fun t => (s_pos hh ω t).ne')
    fun_prop
  exact (hc.integral_hasStrictDerivAt 0 u).hasDerivAt

lemma hasDerivAt_inv_s {h : ℝ} (hh : |h| < 1) (ω u : ℝ) :
    HasDerivAt (fun u => 1 / s h ω u) (-(Dp h ω u / (2 * s h ω u)) / s h ω u ^ 2) u := by
  have := (hasDerivAt_s hh ω u).inv (s_pos hh ω u).ne'
  simp only [one_div]
  exact this

lemma damping_eq {h : ℝ} (hh : |h| < 1) (ω u : ℝ) :
    damping h ω u = Dp h ω u / (2 * s h ω u ^ 2) := by
  rw [s_sq hh]; unfold damping Dp D
  have := (D_pos hh ω u).ne'; unfold D at this
  field_simp

lemma potential_eq {h : ℝ} (hh : |h| < 1) (ω k u : ℝ) :
    potential h ω k k 0 u = k^2 / (2 * s h ω u ^ 2) := by
  rw [s_sq hh]; unfold potential D
  have h1 := hc_lt hh ω u
  have hp : 1 + h * cos (ω*u) ≠ 0 := by
    intro h0; rw [abs_lt] at h1; linarith
  have hm : 1 - h * cos (ω*u) ≠ 0 := by
    intro h0; rw [abs_lt] at h1; linarith
  have hD : 1 - h^2 * cos (ω*u)^2 ≠ 0 := by
    have := (D_pos hh ω u).ne'; unfold D at this; exact this
  field_simp
  ring

end P2_mo_409012

open P2_mo_409012 in
theorem OMA.solution : type_of% @OMA.S_mo_409012_c2.main := by
  intro h ω k hh
  have hZ0 : Z h ω 0 = 0 := by simp [Z]
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · set c := k / √2 with hcdef
    have hc2 : c^2 = k^2 / 2 := by rw [hcdef, div_pow, Real.sq_sqrt (by norm_num)]
    have hc0 : c ≠ 0 := div_ne_zero hk (by positivity)
    -- first derivative
    have hd1 : ∀ A B u, HasDerivAt (fun u => A * cos (c * Z h ω u) + B * sin (c * Z h ω u))
        (c * (1 / s h ω u) * (-A * sin (c * Z h ω u) + B * cos (c * Z h ω u))) u := by
      intro A B u
      have hz := (hasDerivAt_Z hh ω u).const_mul c
      have := ((hz.cos).const_mul A).add ((hz.sin).const_mul B)
      exact this.congr_deriv (by ring)
    have hd2 : ∀ A B u, HasDerivAt
        (fun u => c * (1 / s h ω u) * (-A * sin (c * Z h ω u) + B * cos (c * Z h ω u)))
        (c * (-(Dp h ω u / (2 * s h ω u)) / s h ω u ^ 2) *
            (-A * sin (c * Z h ω u) + B * cos (c * Z h ω u)) +
          c * (1 / s h ω u) * (c * (1 / s h ω u)) *
            (-A * cos (c * Z h ω u) - B * sin (c * Z h ω u))) u := by
      intro A B u
      have hz := (hasDerivAt_Z hh ω u).const_mul c
      have hg := (hasDerivAt_inv_s hh ω u).const_mul c
      have hw := ((hz.sin).const_mul (-A)).add ((hz.cos).const_mul B)
      exact (hg.mul hw).congr_deriv (by simp only [Pi.add_apply]; ring)
    refine ⟨fun A B u => ?_, fun a b => ?_⟩
    · unfold L
      have e1 : deriv (fun u => A * cos (c * Z h ω u) + B * sin (c * Z h ω u)) =
          fun u => c * (1 / s h ω u) * (-A * sin (c * Z h ω u) + B * cos (c * Z h ω u)) :=
        funext fun u => (hd1 A B u).deriv
      rw [e1, (hd2 A B u).deriv, damping_eq hh, potential_eq hh]
      have hs := (s_pos hh ω u).ne'
      have hk2 : k^2 = 2 * c^2 := by rw [hc2]; ring
      rw [hk2]
      beta_reduce
      unfold Dp
      field_simp
      ring
    · refine ⟨a, b * s h ω 0 / c, by simp [hZ0], ?_⟩
      rw [(hd1 _ _ 0).deriv, hZ0]
      have hs := (s_pos hh ω 0).ne'
      simp only [mul_zero, sin_zero, cos_zero]
      field_simp
      try ring
  · subst hk
    have hd1 : ∀ A B u, HasDerivAt (fun u => A + B * Z h ω u) (B * (1 / s h ω u)) u := fun A B u =>
      ((hasDerivAt_Z hh ω u).const_mul B).const_add A
    refine ⟨fun A B u => ?_, fun a b => ?_⟩
    · unfold L
      have e1 : deriv (fun u => A + B * Z h ω u) = fun u => B * (1 / s h ω u) :=
        funext fun u => (hd1 A B u).deriv
      rw [e1, ((hasDerivAt_inv_s hh ω u).const_mul B).deriv, damping_eq hh, potential_eq hh]
      have hs := (s_pos hh ω u).ne'
      unfold Dp
      field_simp
      ring
    · refine ⟨a, b * s h ω 0, by simp [hZ0], ?_⟩
      rw [(hd1 _ _ 0).deriv]
      have hs := (s_pos hh ω 0).ne'
      field_simp
