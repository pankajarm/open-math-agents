import OMAStatements.S_mo_146145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146145.main := by
  intro V J w x y
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [J]
  · simp only [w, J]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show (-(x.2 i)) * y.1 i - x.1 i * (-(y.2 i)) = x.1 i * y.2 i - x.2 i * y.1 i
    ring
  · intro hx
    have e : w x (J x) = ∑ i, (x.1 i ^ 2 + x.2 i ^ 2) := by
      simp only [w, J]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      show x.1 i * x.1 i - x.2 i * (-(x.2 i)) = x.1 i ^ 2 + x.2 i ^ 2
      ring
    rw [e]
    refine lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => by positivity)) (fun h => hx ?_)
    have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h.symm
    have h1 : ∀ i, x.1 i = 0 ∧ x.2 i = 0 := by
      intro i
      have := h' i (Finset.mem_univ i)
      constructor
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by nlinarith [sq_nonneg (x.1 i), sq_nonneg (x.2 i)])
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by nlinarith [sq_nonneg (x.1 i), sq_nonneg (x.2 i)])
    exact Prod.ext (funext fun i => (h1 i).1) (funext fun i => (h1 i).2)
