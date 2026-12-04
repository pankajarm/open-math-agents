import OMAStatements.S_arxiv_2312_15845
import Mathlib

theorem OMA.W231.aux2 : ∀ T : ℕ,
    (∑ t ∈ Finset.Ico 1 T, ((t : ℝ) + 4)^2 * (1 / 4 : ℝ)^t) ≤ 14 := by
  have key : ∀ T : ℕ, (∑ t ∈ Finset.Ico 1 (T+1), ((t : ℝ) + 4)^2 * (1 / 4 : ℝ)^t)
      + (4/3 * ((T:ℝ)+1)^2 + 104/9 * ((T:ℝ)+1) + 692/27) * (1/4 : ℝ)^(T+1) = 260/27 := by
    intro T
    induction T with
    | zero => norm_num
    | succ T ih =>
      rw [Finset.sum_Ico_succ_top (by omega), ← ih]
      push_cast
      ring
  intro T
  rcases T with _ | T
  · simp
  · have := key T
    have : 0 ≤ (4/3 * ((T:ℝ)+1)^2 + 104/9 * ((T:ℝ)+1) + 692/27) * (1/4 : ℝ)^(T+1) := by positivity
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15845.main := OMA.W231.aux2
