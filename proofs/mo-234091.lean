import OMAStatements.S_mo_234091
import Mathlib

namespace OMA.W3002.B

open OMA.S_mo_234091

/-- The monic e_{-1} = X⁻¹ + r⁻¹ X at r = -4. -/
noncomputable def ff : ℤ →₀ ℂ := Finsupp.single (-1) 1 + Finsupp.single 1 (-1 / 4)

theorem ff_apply (k : ℤ) :
    ff k = (if (-1 : ℤ) = k then 1 else 0) + (if (1 : ℤ) = k then -1 / 4 else 0) := by
  simp only [ff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]

theorem ff_zero (k : ℤ) (h1 : k ≠ -1) (h2 : k ≠ 1) : ff k = 0 := by
  rw [ff_apply, if_neg (by omega), if_neg (by omega)]
  simp

theorem hecke : HeckeAction (1 / 2 : ℂ) ff
    (fun j => ((-4 : ℂ) ^ (1 : ℕ) * (1 / 2)) * (-4 : ℂ) ^ (-j) * ff (-j)) := by
  intro j
  by_cases h1 : j = -1
  · subst h1; norm_num [ff_apply]
  by_cases h2 : j = 1
  · subst h2; norm_num [ff_apply]
  by_cases h3 : j = 3
  · subst h3; norm_num [ff_apply]
  have e1 : ff (-(j - 2)) = 0 := ff_zero _ (by omega) (by omega)
  have e2 : ff (-j) = 0 := ff_zero _ (by omega) (by omega)
  have e3 : ff (2 - j) = 0 := ff_zero _ (by omega) (by omega)
  have e4 : ff j = 0 := ff_zero _ (by omega) (by omega)
  simp only [e1, e2, e3, e4]
  ring

theorem not_root : ∀ m : ℕ, 0 < m → (-4 : ℂ) ^ m ≠ 1 := by
  intro m hm h
  have h' : ‖(-4 : ℂ) ^ m‖ = 1 := by rw [h, norm_one]
  rw [norm_pow, norm_neg] at h'
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4] at h'
  have := one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) hm.ne'
  linarith

theorem aux : ¬ (type_of% @OMA.S_mo_234091.main) := by
  intro h
  have hneg : IsNegativeE 1 (-4) (1 / 2) ff := by
    refine ⟨?_, ?_, hecke⟩
    · norm_num [ff_apply]
    · intro j hj
      apply ff_zero
      · intro e; subst e; norm_num at hj
      · intro e; subst e; norm_num at hj
  have := (h.2 1 (-4) (1 / 2) one_pos (by norm_num) not_root (by norm_num) ff hneg).2 1
  norm_num [ff_apply] at this

end OMA.W3002.B

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234091.main) := OMA.W3002.B.aux
