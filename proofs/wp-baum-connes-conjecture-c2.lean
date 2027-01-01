import OMAStatements.S_wp_baum_connes_conjecture_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Equiv.Basic

open OMA.S_wp_baum_connes_conjecture_c2

theorem OMA.solution : type_of% @OMA.S_wp_baum_connes_conjecture_c2.main := by
  intro G I ginst gf fi de χ hχ
  have orth (i j : I) : traceSum χ i j = if i = j then (Fintype.card G : ℂ) else 0 := by
    split
    · next h =>
        subst j
        have hh (g : G) : χ i g * χ i g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        simp only [traceSum, hh]
        simp
    · next h =>
        have hne : ∃ b, χ i b ≠ χ j b := by
          by_contra! H
          exact h (hχ (MonoidHom.ext H))
        obtain ⟨b, hb⟩ := hne
        have cut : χ i b * traceSum χ i j = χ j b * traceSum χ i j := by
          unfold traceSum
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Fintype.sum_equiv (Equiv.mulLeft b)
          intro a
          change _ = χ j b * (χ i (b*a) * χ j ((b*a)⁻¹))
          rw [mul_inv_rev, map_mul, map_mul]
          have e : χ j b * χ j b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
          calc
            _ = χ i b * (χ i a * χ j a⁻¹) * (χ j b * χ j b⁻¹) := by rw [e, mul_one]
            _ = _ := by ac_rfl
        by_contra hn
        exact hb (mul_right_cancel₀ hn cut)
  have assembles (x y : I → ℤ) : Assembles χ x y ↔ x = y := by
    have hcard : (Fintype.card G : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have row (j : I) : (∑ i, (x i : ℂ) * traceSum χ i j) =
        (Fintype.card G : ℂ) * x j := by
      simp [orth, mul_ite, mul_comm]
    constructor
    · intro hx
      funext j
      have he := mul_left_cancel₀ hcard ((row j).symm.trans (hx j))
      exact_mod_cast he
    · rintro rfl
      exact row
  exact ⟨orth, assembles, fun y =>
    ⟨y, (assembles y y).mpr rfl, fun z hz => (assembles z y).mp hz⟩⟩
