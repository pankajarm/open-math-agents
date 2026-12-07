import OMAStatements.S_arxiv_2107_04542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_04542.main := by
  intro Ω _ p q hp hq h1 h2
  set d : Ω → ℝ := fun ω => p ω - q ω with hd
  have hsum : ∑ ω, d ω = 0 := by
    simp only [hd, Finset.sum_sub_distrib, h1, h2, sub_self]
  have habs : ∀ ω, |d ω| = max (d ω) 0 + max (-d ω) 0 := by
    intro ω
    rcases le_total 0 (d ω) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
  have hdiff : ∀ ω, d ω = max (d ω) 0 - max (-d ω) 0 := by
    intro ω
    rcases le_total 0 (d ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hPN : ∑ ω, max (d ω) 0 = ∑ ω, max (-d ω) 0 := by
    have : ∑ ω, d ω = ∑ ω, max (d ω) 0 - ∑ ω, max (-d ω) 0 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun ω _ => hdiff ω)
    linarith
  have hL1 : (∑ ω, |p ω - q ω|) / 2 = ∑ ω, max (d ω) 0 := by
    have : ∑ ω, |p ω - q ω| = ∑ ω, max (d ω) 0 + ∑ ω, max (-d ω) 0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun ω _ => habs ω)
    rw [this, ← hPN]; ring
  have hE : ∀ E : Finset Ω, (∑ ω ∈ E, p ω) - ∑ ω ∈ E, q ω = ∑ ω ∈ E, d ω := by
    intro E; rw [← Finset.sum_sub_distrib]
  rw [hL1]
  apply IsGreatest.csSup_eq
  refine ⟨⟨Finset.univ.filter (fun ω => 0 < d ω), ?_⟩, ?_⟩
  · simp only
    rw [hE, Finset.sum_filter]
    have hnn : 0 ≤ ∑ ω, if 0 < d ω then d ω else 0 := by
      apply Finset.sum_nonneg; intro ω _; split_ifs with h <;> linarith
    rw [abs_of_nonneg hnn]
    apply Finset.sum_congr rfl
    intro ω _
    split_ifs with h
    · rw [max_eq_left h.le]
    · rw [max_eq_right (not_lt.mp h)]
  · rintro x ⟨E, rfl⟩
    simp only
    rw [hE]
    have u1 : ∑ ω ∈ E, d ω ≤ ∑ ω, max (d ω) 0 :=
      (Finset.sum_le_sum (fun ω _ => le_max_left (d ω) 0)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
          (fun ω _ _ => le_max_right _ _))
    have u2 : -∑ ω ∈ E, d ω ≤ ∑ ω, max (-d ω) 0 := by
      rw [← Finset.sum_neg_distrib]
      exact (Finset.sum_le_sum (fun ω _ => le_max_left (-d ω) 0)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
          (fun ω _ _ => le_max_right _ _))
    rw [abs_le]; constructor <;> linarith

