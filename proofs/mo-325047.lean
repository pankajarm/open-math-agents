import OMAStatements.S_mo_325047
import Mathlib
-- Credit: @pankajarm

open Set

theorem x214w2_part1 (ν : ℝ) (f' f'' : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hf : HasDerivAt f' (f'' r) r) :
    HasDerivAt (fun t : ℝ => t ^ (1 + 2 * ν) * f' t)
      (2 * r ^ (1 + 2 * ν) * ((1 / 2 : ℝ) * f'' r + (1 + 2 * ν) / (2 * r) * f' r)) r := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ (1 + 2 * ν) * f' t)
      ((1 + 2 * ν) * r ^ (1 + 2 * ν - 1) * f' r + r ^ (1 + 2 * ν) * f'' r) r :=
    (Real.hasDerivAt_rpow_const (p := 1 + 2 * ν) (Or.inl hr.ne')).mul hf
  convert h1 using 1
  rw [Real.rpow_sub_one hr.ne']
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_325047.main := by
  intro ν
  refine ⟨fun f' f'' r hr hf => x214w2_part1 ν f' f'' r hr hf, ?_, ?_⟩
  · intro r hr
    refine ⟨?_, ?_, ?_⟩
    · exact Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    · have := (Real.hasDerivAt_rpow_const (p := -2 * ν - 1) (Or.inl hr.ne')).const_mul (-2 * ν)
      refine this.congr_deriv ?_
      ring_nf
    · have e : r ^ (-2 * ν - 1) = r ^ (-2 * ν - 2) * r := by
        rw [← Real.rpow_add_one hr.ne']; ring_nf
      rw [e]
      field_simp
      ring
  · intro ε R f' f'' g g' hε hεR hf' hf'' hg hg' hdf hdg
    have hsub : uIcc ε R = Icc ε R := uIcc_of_le hεR
    have hpos : ∀ r ∈ Icc ε R, 0 < r := fun r hr => lt_of_lt_of_le hε hr.1
    have hmin : Ioo (min ε R) (max ε R) = Ioo ε R := by rw [min_eq_left hεR, max_eq_right hεR]
    set u' : ℝ → ℝ := fun r => 2 * r ^ (1 + 2 * ν) * ((1 / 2 : ℝ) * f'' r + (1 + 2 * ν) / (2 * r) * f' r)
      with hu'
    have hrpow : ContinuousOn (fun r : ℝ => r ^ (1 + 2 * ν)) (Icc ε R) :=
      ContinuousOn.rpow_const continuousOn_id (fun r hr => Or.inl (hpos r hr).ne')
    have hu'c : ContinuousOn u' (Icc ε R) := by
      apply ContinuousOn.mul (continuousOn_const.mul hrpow)
      apply ContinuousOn.add (continuousOn_const.mul hf'')
      apply ContinuousOn.mul _ hf'
      apply ContinuousOn.div continuousOn_const (continuousOn_const.mul continuousOn_id)
      intro r hr; have := hpos r hr; show (2:ℝ) * r ≠ 0; positivity
    have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun t => t ^ (1 + 2 * ν) * f' t) (u' := u') (v := g) (v' := g') (a := ε) (b := R)
      (by rw [hsub]; exact hrpow.mul hf') (by rw [hsub]; exact hg)
      (by
        rw [hmin]; intro x hx
        exact x214w2_part1 ν f' f'' x (hε.trans hx.1) (hdf x hx))
      (by rw [hmin]; exact hdg)
      (by apply ContinuousOn.intervalIntegrable; rw [hsub]; exact hu'c)
      (by apply ContinuousOn.intervalIntegrable; rw [hsub]; exact hg')
    have e2 : (∫ r in ε..R, ((1 / 2 : ℝ) * f'' r + (1 + 2 * ν) / (2 * r) * f' r) *
            g r * (2 * r ^ (1 + 2 * ν))) = ∫ r in ε..R, u' r * g r := by
      congr 1; funext r; simp only [hu']; ring
    rw [e2]
    linarith
