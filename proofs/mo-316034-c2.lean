import OMAStatements.S_mo_316034_c2
import Mathlib

namespace Wu1M316034

open OMA.S_mo_316034_c2

lemma lor_hh (x y h k : ℝ) (hh : h ≠ 0) (hk : k ≠ 0) :
    lorentz (hor x h) (hor y k) / 2 = (x - y) ^ 2 / (h * k) := by
  simp [lorentz, hor]
  field_simp
  ring

lemma lor_hc (x h c : ℝ) (hh : h ≠ 0) :
    lorentz (hor x h) (cusp c) / 2 = c / h := by
  simp [lorentz, hor, cusp]
  field_simp
  ring

lemma shift_hor (x h : ℝ) (hh : h ≠ 0) : shift (hor x h) = hor (x + 1) h := by
  ext i
  fin_cases i <;> simp [shift, hor] <;> field_simp <;> ring

lemma lam_hh (x y h k : ℝ) (hx : x < y) (hh : 0 < h) (hk : 0 < k) :
    lam (hor x h) (hor y k) = (y - x) / (Real.sqrt h * Real.sqrt k) := by
  unfold lam
  rw [lor_hh x y h k hh.ne' hk.ne', Real.sqrt_div (sq_nonneg _), Real.sqrt_mul hh.le,
    show (x - y) ^ 2 = (y - x) ^ 2 by ring, Real.sqrt_sq (by linarith)]

lemma lam_hc (x h c : ℝ) (hh : 0 < h) (hc : 0 < c) :
    lam (hor x h) (cusp c) = Real.sqrt c / Real.sqrt h := by
  unfold lam
  rw [lor_hc x h c hh.ne', Real.sqrt_div hc.le]


theorem sol : type_of% @OMA.S_mo_316034_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h c hh
    refine ⟨?_, ?_, shift_hor x h hh, ?_⟩
    · simp [lorentz, hor]; field_simp; ring
    · simp [lorentz, cusp]
    · ext i; fin_cases i <;> simp [shift, cusp]
  · intro u v
    simp [lorentz, shift]; ring
  · intro x y z hx hy hz c hxy hyz h1 h2 h3 hc
    rw [lam_hh x z hx hz (by linarith) h1 h3, lam_hh x y hx hy hxy h1 h2,
      lam_hh y z hy hz hyz h2 h3, lam_hc _ _ _ h1 hc, lam_hc _ _ _ h2 hc, lam_hc _ _ _ h3 hc]
    have a1 := Real.sqrt_pos.2 h1
    have a2 := Real.sqrt_pos.2 h2
    have a3 := Real.sqrt_pos.2 h3
    field_simp
    ring
  · intro x h c hh hc
    rw [shift_hor x h hh.ne', lam_hh x (x + 1) h h (by linarith) hh hh, lam_hc _ _ _ hh hc,
      lam_hc _ _ _ hh (inv_pos.2 hc), Real.sqrt_inv]
    have a1 := Real.sqrt_pos.2 hh
    have a2 := Real.sqrt_pos.2 hc
    have : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
    field_simp
    ring
  · intro x y hx hy c hxy hyx h1 h2 hc
    rw [shift_hor x hx h1.ne', lam_hh x y hx hy hxy h1 h2, lam_hh y (x + 1) hy hx hyx h2 h1,
      lam_hc _ _ _ h1 (inv_pos.2 hc), lam_hc _ _ _ h2 hc, Real.sqrt_inv]
    have a1 := Real.sqrt_pos.2 h1
    have a2 := Real.sqrt_pos.2 h2
    have a3 := Real.sqrt_pos.2 hc
    field_simp
    ring
  · intro x y z hx hy hz c hxy hyz h1 h2 h3 hc
    rw [lam_hh x y hx hy hxy h1 h2, lam_hh y z hy hz hyz h2 h3, lam_hc _ _ _ h1 hc,
      lam_hc _ _ _ h3 hc]
    have a1 := Real.sqrt_pos.2 h1
    have a2 := Real.sqrt_pos.2 h2
    have a3 := Real.sqrt_pos.2 h3
    have a4 := Real.sqrt_pos.2 hc
    have b1 : (0:ℝ) < z - y := by linarith
    field_simp

end Wu1M316034

theorem OMA.solution : type_of% @OMA.S_mo_316034_c2.main := Wu1M316034.sol
