import OMAStatements.S_mo_380230_c2
import Mathlib

open Polynomial OMA.S_mo_380230_c2

private theorem sqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private theorem sqrt5_lt : Real.sqrt 5 < 3 := by
  nlinarith [sqrt5, Real.sqrt_nonneg 5]

private theorem sqrt5_gt : 2 < Real.sqrt 5 := by
  nlinarith [sqrt5, Real.sqrt_nonneg 5]

private theorem hprod :
    (X - C ((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ))) * (X - C ((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)))
      = X ^ 2 - X - 1 := by
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, sqrt5]; norm_num
  have hab : ((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) + ((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) = 1 := by
    push_cast; ring
  have hmul : ((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) * ((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) = -1 := by
    push_cast
    field_simp
    ring_nf
    rw [h5]
    ring
  calc (X - C ((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ))) * (X - C ((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)))
      = X ^ 2 - C (((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) + ((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ))) * X
        + C (((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) * ((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ))) := by
        simp only [map_add, map_mul]; ring
    _ = X ^ 2 - X - 1 := by rw [hab, hmul]; simp; ring

private theorem factor :
    ((X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)) =
      (X - C ((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ))) * (X - C ((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ))) := by
  have hL : ((X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)) = X ^ 2 - X - 1 := by simp
  rw [hL, hprod]

private theorem measure_golden : M (X ^ 2 - X - 1) = (1 + Real.sqrt 5) / 2 := by
  have h1 : (1 : ℝ) < (1 + Real.sqrt 5) / 2 := by nlinarith [sqrt5_gt]
  have h2 : |((1 - Real.sqrt 5) / 2 : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [sqrt5_gt, sqrt5_lt]
  rw [M, factor, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
    Polynomial.mahlerMeasure_X_sub_C, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by linarith : (0:ℝ) < (1 + Real.sqrt 5) / 2)]
  rw [max_eq_right h1.le, max_eq_left h2.le, mul_one]

private theorem coeff_le (p : ℤ[X]) (_hm : p.Monic) (_hd : p.natDegree = 2) :
    (|p.coeff 0| : ℝ) ≤ M p := by
  have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 (p.map (Int.castRingHom ℂ))
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Polynomial.coeff_map] at h
  rw [M]
  refine le_trans (le_of_eq ?_) h
  simp [Complex.norm_intCast]

theorem OMA.solution : type_of% @OMA.S_mo_380230_c2.main := by
  refine ⟨measure_golden, by nlinarith [sqrt5_gt], coeff_le, ?_⟩
  intro p hm hd hc
  have h := coeff_le p hm hd
  have : (2 : ℝ) ≤ (|p.coeff 0| : ℝ) := by exact_mod_cast hc
  linarith
