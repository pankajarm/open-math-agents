import OMAStatements.S_arxiv_1809_01262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01262.main := by
  intro P _ _ _ _ height K A h ν
  have := congrArg (fun f => f ν) h
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, OMA.S_arxiv_1809_01262.layer,
    Finsupp.single_apply, Finset.sum_filter] at this
  rw [Finset.sum_filter]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [this]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.smul_sum]
  rw [Finset.sum_eq_single ν]
  · split_ifs <;> simp [mul_comm]
  · intro b _ hb
    split_ifs <;> simp [hb]
  · simp
