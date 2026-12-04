import OMAStatements.S_mo_267209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  have key : ∀ a b : ℕ, 0 < b → b ≤ a → (1 : ℚ) / a ≤ 1 / b := by
    intro a b hb hab
    apply one_div_le_one_div_of_le
    · exact_mod_cast hb
    · exact_mod_cast hab
  refine ⟨?_, by norm_num⟩
  intro p q r hp hpq hqr h
  by_cases hp4 : 4 ≤ p
  · have h1 := key p 4 (by norm_num) hp4
    have h2 := key q 4 (by norm_num) (by omega)
    have h3 := key r 4 (by norm_num) (by omega)
    norm_num at h1 h2 h3 ⊢
    linarith
  have hp' : p = 2 ∨ p = 3 := by omega
  rcases hp' with rfl | rfl
  · by_cases hq6 : 6 ≤ q
    · have h2 := key q 6 (by norm_num) hq6
      have h3 := key r 6 (by norm_num) (by omega)
      norm_num at h2 h3 ⊢
      linarith
    · have hq' : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases hq' with rfl | rfl | rfl | rfl
      · have h3 : (0 : ℚ) ≤ 1 / r := by positivity
        norm_num at h ⊢
        linarith
      · by_cases hr : 7 ≤ r
        · have h3 := key r 7 (by norm_num) hr
          norm_num at h3 ⊢
          linarith
        · interval_cases r <;> norm_num at h
      · by_cases hr : 5 ≤ r
        · have h3 := key r 5 (by norm_num) hr
          norm_num at h3 ⊢
          linarith
        · interval_cases r <;> norm_num at h
      · have h3 := key r 5 (by norm_num) (by omega)
        norm_num at h3 ⊢
        linarith
  · by_cases hq4 : 4 ≤ q
    · have h2 := key q 4 (by norm_num) hq4
      have h3 := key r 4 (by norm_num) (by omega)
      norm_num at h2 h3 ⊢
      linarith
    · have hq3 : q = 3 := by omega
      subst hq3
      by_cases hr : 4 ≤ r
      · have h3 := key r 4 (by norm_num) hr
        norm_num at h3 ⊢
        linarith
      · interval_cases r <;> norm_num at h
