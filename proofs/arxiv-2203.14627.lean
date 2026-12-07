import OMAStatements.S_arxiv_2203_14627
import Mathlib

theorem OMA.aux_2203_14627 (m n : ℕ) (r : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (a : Fin (m + 1) → ℝ) (ha : ∑ i, a i = 1) :
    ∑ i, a i • r i = r 0 + ∑ i : Fin m, a i.succ • (r i.succ - r 0) := by
  rw [Fin.sum_univ_succ] at ha
  rw [Fin.sum_univ_succ]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have h0 : a 0 = 1 - ∑ i : Fin m, a i.succ := by linarith
  rw [h0, sub_smul, one_smul]
  abel

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_14627.main := by
  intro m n r
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun i => a i.succ, by rw [OMA.aux_2203_14627 m n r a ha]⟩
  · rintro ⟨w, rfl⟩
    have ha : ∑ i, (Fin.cons (1 - ∑ i, w i) w : Fin (m + 1) → ℝ) i = 1 := by
      rw [Fin.sum_univ_succ]; simp
    refine ⟨Fin.cons (1 - ∑ i, w i) w, ha, ?_⟩
    rw [OMA.aux_2203_14627 m n r _ ha]
    simp

