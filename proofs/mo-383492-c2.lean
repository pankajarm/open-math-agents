import OMAStatements.S_mo_383492_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_383492_c2

theorem OMA.solution : type_of% @OMA.S_mo_383492_c2.main := by
  intro a b c d z w det hw J hJ
  have lift (n : ℕ) (ρ f A f' A' : ℂ)
      (hf : f' = ρ*J^n*(J*f+c*A)) (hA : J*A' = ρ*J^n*A) (X Y : ℂ) :
      form n w f' A' X Y =
        ρ * form n z f A (a*X+c*Y) (b*X+d*Y) := by
    have hw' : J*w = a*z+b := hw
    have hu : z*(a*X+c*Y)+(b*X+d*Y) = J*(w*X+Y) := by
      rw [mul_add J, ← mul_assoc J w, hw']
      dsimp [J]
      ring
    have hx : J*(a*X+c*Y) = J*c*(w*X+Y)+X := by
      rw [mul_add (J*c), ← mul_assoc _ w, mul_right_comm J c w, hw']
      dsimp [J]
      linear_combination X * det
    unfold form
    rw [hu, mul_pow, hf]
    apply mul_left_cancel₀ hJ
    linear_combination X * (w*X+Y)^n * hA -
      ρ*J^n*(w*X+Y)^n*A * hx
  refine ⟨lift, ?_⟩
  intro e e' u u' v v' H H' D D' k χ μ he hu hv hH hD hn hn'
  have hμ : μ = J^5*D/D' := (eq_div_iff hn').mpr hD
  refine ⟨by simp [first, form], by simp [second, form]; ring, ?_⟩
  intro X Y
  constructor
  · unfold first
    apply lift
    · rw [he, hu, hv, hμ]
      field_simp
      ring
    · rw [hu, hμ]
      field_simp
  · unfold second
    rw [lift 0 χ H 0 H' 0 (by rw [hH]; ring) (by ring),
        lift 2 χ (H*e) (k*H) (H'*e') (k*H')
          (by rw [hH, he]; ring) (by rw [hH]; ring)]
    ring
