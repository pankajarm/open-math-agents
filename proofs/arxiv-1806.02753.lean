import OMAStatements.S_arxiv_1806_02753
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_02753.main := by
  intro a b gap _
  have hc : ∀ n, a + b + 1 ≤ n →
      ((OMA.S_arxiv_1806_02753.shiftedPairs a gap n ∩
        OMA.S_arxiv_1806_02753.shiftedPairs b gap n).card) + max a b = n + min a b := by
    intro n hn
    unfold OMA.S_arxiv_1806_02753.shiftedPairs
    rw [← Finset.map_inter, Finset.card_map, Finset.Ioc_inter_Ioc, Nat.card_Ioc]
    omega
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) - ((max a b : ℕ) - (min a b : ℕ) : ℝ) / n)
      atTop (𝓝 1) := by
    have := tendsto_const_div_atTop_nhds_zero_nat (((max a b : ℕ) - (min a b : ℕ) : ℝ))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (a + b + 1)] with n hn
  have h := hc n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    positivity
  have h' : ((OMA.S_arxiv_1806_02753.shiftedPairs a gap n ∩
        OMA.S_arxiv_1806_02753.shiftedPairs b gap n).card : ℝ) =
        n + (min a b : ℕ) - (max a b : ℕ) := by
    have := congrArg (fun k : ℕ => (k : ℝ)) h
    push_cast at this ⊢
    linarith
  rw [h']
  field_simp
  ring
