import OMAStatements.S_arxiv_1810_09760_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_arxiv_1810_09760_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09760_c2.main := by
  intro a b c v hc
  intro s F
  dsimp only [F]
  have pos (t : ℝ) (h : localTime s t) : 1/2 < 1+s*t := by
    linarith [(abs_lt.mp h).1]
  have rate (t : ℝ) : flow s a t + flow s b t + flow s c t = s/(1+s*t) := by
    unfold flow
    rw [← add_div, ← add_div]
  refine ⟨fun y => by simp [flow], ?_, ?_⟩
  · intro t ht
    unfold constraint
    rw [rate]
    unfold flow
    simp only [div_pow, ← add_div]
    exact congrArg (fun z => z / (1+s*t)^2) hc
  · intro t u ht hu
    have pt : 0 < 1+s*t := by linarith [pos t ht]
    have pu : 0 < 1+s*u := by linarith [pos u hu]
    rw [rate]
    refine ⟨?_,?_,?_⟩
    · intro y
      unfold flow
      rw [abs_div, abs_of_pos pt, div_le_iff₀ pt]
      nlinarith [mul_le_mul_of_nonneg_left (pos t ht).le (abs_nonneg y)]
    · intro y
      unfold flow
      field_simp
      <;> ring
    · intro y
      have e : 1+s/(1+s*t)*(u-t) = (1+s*u)/(1+s*t) := by
        field_simp
        <;> ring
      unfold flow
      rw [e]
      field_simp
