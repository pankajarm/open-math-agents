import OMAStatements.S_mo_52516
import Mathlib
-- Credit: @pankajarm

noncomputable def OMA.x52516_i : ℤ →+ ℂ :=
  AddMonoidHom.mk' (fun k : ℤ => (2 * Real.pi * k : ℂ) * Complex.I) (by
    intro a b; push_cast; ring)

noncomputable def OMA.x52516_p : Multiplicative ℂ →* ℂˣ where
  toFun z := Units.mk0 (Complex.exp (Multiplicative.toAdd z)) (Complex.exp_ne_zero _)
  map_one' := by ext; simp
  map_mul' := by intro a b; ext; simp [Complex.exp_add]

theorem OMA.solution : type_of% @OMA.S_mo_52516.main := by
  refine ⟨OMA.x52516_i, OMA.x52516_p, fun k => rfl, fun z => rfl, ?_, ?_, ?_, ?_⟩
  · intro a b h
    have h' : (2 * Real.pi * a : ℂ) * Complex.I = (2 * Real.pi * b : ℂ) * Complex.I := h
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (a : ℂ) = b := by
      have := mul_right_cancel₀ Complex.I_ne_zero h'
      have := mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) this
      exact this
    exact_mod_cast this
  · intro u
    refine ⟨Multiplicative.ofAdd (Complex.log u), ?_⟩
    ext
    simp [OMA.x52516_p, Complex.exp_log u.ne_zero]
  · intro z
    have : OMA.x52516_p (Multiplicative.ofAdd z) = 1 ↔ Complex.exp z = 1 := by
      rw [Units.ext_iff]; simp [OMA.x52516_p]
    rw [this, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, by rw [hn]; show (2 * Real.pi * n : ℂ) * Complex.I = _; ring⟩
    · rintro ⟨n, hn⟩; exact ⟨n, by rw [← hn]; show (2 * Real.pi * n : ℂ) * Complex.I = _; ring⟩
  · rintro ⟨s, hs⟩
    have h1 : s (-1) * s (-1) = 1 := by rw [← map_mul]; simp
    have h2 : Multiplicative.toAdd (s (-1)) = 0 := by
      have : Multiplicative.toAdd (s (-1) * s (-1)) = 0 := by rw [h1]; rfl
      rw [toAdd_mul] at this
      have : (2 : ℂ) * Multiplicative.toAdd (s (-1)) = 0 := by rw [two_mul]; exact this
      simpa using this
    have h3 : s (-1) = 1 := h2
    have := hs (-1)
    rw [h3, map_one] at this
    have h4 : ((1 : ℂˣ) : ℂ) = ((-1 : ℂˣ) : ℂ) := congrArg Units.val this
    norm_num at h4
