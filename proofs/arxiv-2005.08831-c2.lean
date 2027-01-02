import OMAStatements.S_arxiv_2005_08831_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2005_08831_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08831_c2.main := by
  intro I b W X Y L g pos lip start mono cover bound estimate h0 hx hy
  have cell : ∀ n, X (g n) = Y (g n) →
      ∀ t, g n ≤ t → t ≤ g (n+1) → X t = Y t := by
    intro n he
    let S := {a : ℝ | ∃ t, g n ≤ t ∧ t ≤ g (n+1) ∧ |X t-Y t| = a}
    have gn : 0 ≤ g n := start ▸ mono (Nat.zero_le n)
    have ne : (0:ℝ) ∈ S :=
      ⟨g n,le_rfl,mono (Nat.le_succ n),by rw [he, sub_self, abs_zero]⟩
    obtain ⟨C,hC⟩ := bound n
    have ub : BddAbove S := by
      refine ⟨C, ?_⟩
      rintro _ ⟨u,hl,hr,rfl⟩
      exact hC u hl hr
    let M := sSup S
    have hm : 0 ≤ M := le_csSup ub ne
    have each : ∀ t, g n ≤ t → t ≤ g (n+1) → |X t-Y t| ≤ M :=
      fun t hl hr => le_csSup ub ⟨t,hl,hr,rfl⟩
    have small : M ≤ M/2 := by
      apply csSup_le (show S.Nonempty from ⟨0,ne⟩)
      rintro _ ⟨t,hl,hr,rfl⟩
      rw [hx (g n) t gn hl, hy (g n) t gn hl, he, add_sub_add_left_eq_sub]
      apply estimate n t M hl hr hm
      intro r ha hb
      exact (lip _ _ _).trans (mul_le_mul_of_nonneg_left (each r ha (hb.trans hr)) (pos r))
    intro t hl hr
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    exact (each _ hl hr).trans (by linarith)
  have nodes : ∀ n, X (g n) = Y (g n) := by
    intro n
    induction n with
    | zero => rwa [start]
    | succ n ih => exact cell n ih _ (mono (Nat.le_succ n)) le_rfl
  intro t ht
  obtain ⟨n,hl,hr⟩ := cover t ht
  exact cell n (nodes n) t hl hr
