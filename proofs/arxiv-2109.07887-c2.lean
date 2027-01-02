import OMAStatements.S_arxiv_2109_07887_c2
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2109_07887_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07887_c2.main := by
  intro g r χ s a b d v hg hr stalk add
  have hv (i) (hi : i ∈ s) : 0 ≤ v i := by
    obtain ⟨h, k, _, l⟩ := stalk i hi
    omega
  have each (i) (hi : i ∈ s) : b i - a i = v i - r := by
    obtain ⟨_, _, h, k⟩ := stalk i hi
    omega
  have total : χ = 2*(g-1)*r + ∑ i ∈ s, v i := by
    rw [add, Finset.sum_congr rfl each, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have nonneg := Finset.sum_nonneg hv
  have ng : 0 ≤ 2*(g-1)*r := mul_nonneg (by omega) hr
  refine ⟨total, by omega, ?_⟩
  constructor
  · intro h
    have h1 : 2*(g-1)*r = 0 := by omega
    have h2 : ∑ i ∈ s, v i = 0 := by omega
    constructor
    · rcases mul_eq_zero.mp h1 with hm | hm
      · exact Or.inl (by omega)
      · exact Or.inr hm
    · exact (Finset.sum_eq_zero_iff_of_nonneg hv).mp h2
  · rintro ⟨e, van⟩
    rw [total, Finset.sum_eq_zero van]
    rcases e with h | h <;> simp [h]
