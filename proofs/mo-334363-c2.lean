import OMAStatements.S_mo_334363_c2
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_334363_c2

set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_mo_334363_c2.main := by
  intro A _ D J ev x u R a b c d mul dj plate one dx dr da db dc dd inv F G f
  have cancel : ∀ y : A, (1+x*x)^2*(y*u^2) = y := by
    intro y
    rw [mul_left_comm, ← mul_pow, inv, one_pow, mul_one]
  have hf : (1+x*x)^2*D (D F) = a*x+b := by
    unfold F
    rw [dj, dj, cancel]
  have hg : (1+x*x)^2*D (D (D G)) + F*(1+x*x)*D (D F) = d := by
    unfold G
    rw [dj, dj, map_add, dc, zero_add, dj, cancel, sub_add_cancel]
  refine ⟨?_,?_,hg,?_⟩
  · unfold f G F
    simp only [map_add, mul, dr, zero_mul, zero_add, dj, plate, map_mul,
      mul_zero, add_zero]
  · unfold f G F
    simp only [map_add, map_mul, plate, mul_zero, add_zero]
  · have h₀ := congrArg D (congrArg D hf)
    have h₁ := congrArg D hg
    simp only [pow_two, map_add, mul, one, dx, da, db, dd, zero_mul,
      zero_add, add_zero, mul_one, one_mul] at h₀ h₁
    let p := 1+x*x
    refine ⟨2*x*(F*D (D G)+G*D (D F)+R*G*D (D G)) +
      p*(F*D (D (D G))+G*D (D (D F))+R*G*D (D (D G)) +
        D F*D (D G)+D G*D (D F)+R*D G*D (D G)), ?_⟩
    have jet : ∀ X Y, D (X+R*Y) = D X + R*D Y := by
      intro X Y
      rw [map_add, mul, dr, zero_mul, zero_add]
    unfold p trunc f
    simp only [jet]
    linear_combination h₀ + R*h₁
