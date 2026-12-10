import OMAStatements.S_mo_234343
import Mathlib

open OMA.S_mo_234343 in
theorem OMA.solution : type_of% @OMA.S_mo_234343.main := by
  intro V _ edge S hreach
  classical
  have key : ∀ v : V, (Pi.single v (1 : ℝ) : V → ℝ) ∈
      Submodule.span ℝ (indicator '' {p | FromSource edge S p}) := by
    intro v
    obtain ⟨p, hp⟩ := hreach v
    cases hp with
    | start hv =>
      apply Submodule.subset_span
      refine ⟨[v], FromSource.start hv, ?_⟩
      funext w
      by_cases h : w = v
      · subst h; simp [indicator]
      · simp [indicator, h]
    | @extend u _ q hq he hnot =>
      have h1 : indicator (v :: u :: q) ∈
          Submodule.span ℝ (indicator '' {p | FromSource edge S p}) :=
        Submodule.subset_span ⟨_, FromSource.extend hq he hnot, rfl⟩
      have h2 : indicator (u :: q) ∈
          Submodule.span ℝ (indicator '' {p | FromSource edge S p}) :=
        Submodule.subset_span ⟨_, hq, rfl⟩
      have h3 := Submodule.sub_mem _ h1 h2
      convert h3 using 1
      funext w
      by_cases h : w = v
      · subst h
        have : w ∉ u :: q := hnot
        simp only [Pi.sub_apply, indicator, Pi.single_apply]
        simp [this]
      · simp only [Pi.sub_apply, indicator, Pi.single_apply, if_neg h]
        by_cases hw : w ∈ u :: q
        · rw [if_pos (List.mem_cons_of_mem _ hw), if_pos hw]; norm_num
        · have : w ∉ v :: u :: q := by
            simp only [List.mem_cons, not_or] at hw ⊢
            exact ⟨h, hw⟩
          rw [if_neg this, if_neg hw]; norm_num
  rw [eq_top_iff]
  intro x _
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ (fun v _ => ?_)
  have : (Pi.single v (x v) : V → ℝ) = x v • Pi.single v (1 : ℝ) := by
    rw [← Pi.single_smul]; simp
  rw [this]
  exact Submodule.smul_mem _ _ (key v)
