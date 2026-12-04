import OMAStatements.S_arxiv_1903_03998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998.main := by
  intro n m R _ ordinary strict e he x q
  unfold OMA.S_arxiv_1903_03998.llt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hs : ∀ f ∈ strict, c f.1 < c f.2
  · by_cases hlt : c e.1 < c e.2
    · have hs' : ∀ f ∈ insert e strict, c f.1 < c f.2 := by
        intro f hf
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact hlt
        · exact hs f hf
      have hnot : e ∉ ordinary.filter (fun f => c f.1 < c f.2) := by
        intro h; exact he (Finset.mem_filter.1 h).1
      rw [if_pos hs, if_pos hs, if_pos hs', Finset.filter_insert, if_pos hlt,
        Finset.card_insert_of_notMem hnot]
      ring
    · have hs' : ¬ ∀ f ∈ insert e strict, c f.1 < c f.2 := fun h =>
        hlt (h e (Finset.mem_insert_self _ _))
      rw [if_pos hs, if_pos hs, if_neg hs', Finset.filter_insert, if_neg hlt]
      ring
  · have hs' : ¬ ∀ f ∈ insert e strict, c f.1 < c f.2 := fun h =>
      hs (fun f hf => h f (Finset.mem_insert_of_mem hf))
    rw [if_neg hs, if_neg hs, if_neg hs']
    ring
