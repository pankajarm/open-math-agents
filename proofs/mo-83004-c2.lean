import OMAStatements.S_mo_83004_c2
import Mathlib

namespace W6_83004

lemma approx_zero (n : ℕ) : |(0 : ℝ) - ((0 : ℚ) : ℝ)| ≤ (1 / 2 : ℝ) ^ n := by
  simp

lemma approx_step (N n : ℕ) :
    |((1 / 2 : ℝ) ^ N) - (((if n < N then 0 else (1 / 2 : ℚ) ^ N : ℚ)) : ℝ)| ≤ (1 / 2 : ℝ) ^ n := by
  by_cases h : n < N
  · simp only [h, if_true, Rat.cast_zero, sub_zero]
    rw [abs_of_pos (by positivity)]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le
  · simp only [h, if_false]
    push_cast
    simp

end W6_83004

theorem OMA.solution : type_of% @OMA.S_mo_83004_c2.main := by
  rintro ⟨D, hD, hfin⟩
  obtain ⟨N, hN⟩ := hfin (fun _ => 0) (fun _ => 0)
  have h0 : D (fun _ => 0) (fun _ => 0) = true :=
    (hD 0 0 _ _ W6_83004.approx_zero W6_83004.approx_zero).2 rfl
  let b : ℕ → ℚ := fun n => if n < N then 0 else (1 / 2 : ℚ) ^ N
  have hb : ∀ n < N, (fun _ => (0 : ℚ)) n = 0 ∧ b n = 0 := by
    intro n hn
    exact ⟨rfl, by simp [b, hn]⟩
  have h1 : D (fun _ => 0) b = true := by
    rw [hN (fun _ => 0) b hb]
    exact h0
  have h2 := (hD 0 ((1 / 2 : ℝ) ^ N) (fun _ => 0) b W6_83004.approx_zero
    (fun n => W6_83004.approx_step N n)).1 h1
  have h3 : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
  linarith
