import OMAStatements.S_mo_239428

namespace OMA.S_mo_239428.Sol3
open PowerSeries

theorem coeffE (n : ℕ) :
    coeff n (rescale (-1 : ℚ) (exp ℚ)) = (-1 : ℚ) ^ n / (n.factorial : ℚ) := by
  rw [coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

theorem part1 : (X * toddQuot = 1 - rescale (-1 : ℚ) (exp ℚ)) := by
  ext n
  rcases n with _ | m
  · show coeff 0 (X * toddQuot) = coeff 0 (1 - rescale (-1 : ℚ) (exp ℚ))
    rw [map_sub, coeffE]; simp
  · rw [coeff_succ_X_mul, map_sub, coeffE, toddQuot, coeff_mk, coeff_one]
    simp [pow_succ]
    ring

theorem q0 : constantCoeff toddQuot ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, toddQuot, coeff_mk]; simp

theorem EE : rescale (-1 : ℚ) (rescale (-1 : ℚ) (exp ℚ)) = exp ℚ := by
  rw [← RingHom.comp_apply, ← rescale_mul]; simp

theorem Eexp : rescale (-1 : ℚ) (exp ℚ) * exp ℚ = 1 := by
  have := exp_mul_exp_eq_exp_add (A := ℚ) (-1) 1
  rw [rescale_one, RingHom.id_apply] at this
  rw [this]; simp

theorem ne1 : (1 - exp ℚ : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  simp [coeff_exp] at this

theorem uniq (T : PowerSeries ℚ) (h : T * (1 - rescale (-1 : ℚ) (exp ℚ)) = X) :
    T = toddQuot⁻¹ := by
  rw [← part1] at h
  have h2 : X * (T * toddQuot) = X * 1 := by
    calc X * (T * toddQuot) = T * (X * toddQuot) := by ring
      _ = X * 1 := by rw [h, mul_one]
  have h3 := mul_left_cancel₀ X_ne_zero h2
  exact (PowerSeries.eq_inv_iff_mul_eq_one q0).2 h3

theorem part3 (T : PowerSeries ℚ) (h : T * (1 - rescale (-1 : ℚ) (exp ℚ)) = X) :
    rescale (-1 : ℚ) T = rescale (-1 : ℚ) (exp ℚ) * T ∧
      T - rescale (-1 : ℚ) T = X := by
  have h1 : rescale (-1 : ℚ) T * (1 - exp ℚ) = -X := by
    have := congrArg (rescale (-1 : ℚ)) h
    rw [map_mul, map_sub, map_one, EE] at this
    rw [this]; simp
  have h2 : (rescale (-1 : ℚ) (exp ℚ) * T) * (1 - exp ℚ) = -X := by
    have : (rescale (-1 : ℚ) (exp ℚ) * T) * (1 - exp ℚ)
        = - (T * (1 - rescale (-1 : ℚ) (exp ℚ))) := by
      linear_combination (-T) * Eexp
    rw [this, h]
  have h3 : rescale (-1 : ℚ) T = rescale (-1 : ℚ) (exp ℚ) * T := by
    have : (rescale (-1 : ℚ) T - rescale (-1 : ℚ) (exp ℚ) * T) * (1 - exp ℚ) = 0 := by
      rw [sub_mul, h1, h2, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ne1)
  refine ⟨h3, ?_⟩
  rw [h3, ← h]; ring

theorem part4 (T : PowerSeries ℚ) (h : T * (1 - rescale (-1 : ℚ) (exp ℚ)) = X) :
      coeff 0 T = 1 ∧
      coeff 1 T = 1 / 2 ∧
      coeff 2 T = 1 / 12 ∧
      coeff 3 T = 0 ∧
      coeff 4 T = -1 / 720 ∧
      coeff 5 T = 0 := by
  have e : ∀ n, coeff n (T * (1 - rescale (-1 : ℚ) (exp ℚ))) = coeff n (X : PowerSeries ℚ) := by
    intro n; rw [h]
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  have e6 := e 6
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, map_sub, coeffE, coeff_one, coeff_X] at e1 e2 e3 e4 e5 e6
  norm_num [Nat.factorial] at e1 e2 e3 e4 e5 e6
  rw [coeff_zero_eq_constantCoeff_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem part6 (d g : ℤ) :
      coeff 1 ((1 + C (d : ℚ) * X) *
        (1 + C ((1 - g : ℤ) : ℚ) * X)) = (d + 1 - g : ℚ) := by
  have : ((1 + C (d : ℚ) * X) * (1 + C ((1 - g : ℤ) : ℚ) * X) : PowerSeries ℚ)
      = 1 + C ((d : ℚ) + ((1 - g : ℤ) : ℚ)) * X + C ((d : ℚ) * ((1 - g : ℤ) : ℚ)) * X ^ 2 := by
    simp only [map_add, map_mul]; ring
  rw [this, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow, coeff_one]
  simp
  ring

end OMA.S_mo_239428.Sol3

open OMA.S_mo_239428 OMA.S_mo_239428.Sol3 in
theorem OMA.solution : type_of% @OMA.S_mo_239428.main := by
  refine ⟨part1, ⟨toddQuot⁻¹, ?_, fun T hT => uniq T hT⟩, part3, part4,
    fun a b => PowerSeries.exp_mul_exp_eq_exp_add a b, part6⟩
  show toddQuot⁻¹ * _ = _
  rw [← part1, mul_comm PowerSeries.X, ← mul_assoc, PowerSeries.inv_mul_cancel _ q0, one_mul]
