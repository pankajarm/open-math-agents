import OMAStatements.S_erdos_531_c2
import Mathlib

namespace E531Pf
open OMA.S_erdos_531_c2

theorem mono (k N : ℕ) (h : ForcesMonoSums k N) : ForcesMonoSums k (N + 1) := by
  intro red hred
  have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 (N + 1) := Finset.Icc_subset_Icc le_rfl (Nat.le_succ N)
  obtain ⟨A, hA, hmono⟩ := h (red ∩ Finset.Icc 1 N) (Finset.mem_powerset.2 Finset.inter_subset_right)
  refine ⟨A, ?_, ?_⟩
  · rw [Finset.mem_powersetCard] at hA ⊢
    exact ⟨hA.1.trans hsub, hA.2⟩
  · rcases hmono with h1 | h2
    · exact Or.inl (h1.trans Finset.inter_subset_left)
    · right
      intro x hx
      have hx' := h2 hx
      rw [Finset.mem_sdiff] at hx' ⊢
      refine ⟨hsub hx'.1, fun hr => hx'.2 (Finset.mem_inter.2 ⟨hr, hx'.1⟩)⟩

theorem mono_le (k N M : ℕ) (h : ForcesMonoSums k N) (hNM : N ≤ M) : ForcesMonoSums k M := by
  induction M, hNM using Nat.le_induction with
  | base => exact h
  | succ M _ ih => exact mono k M ih

theorem not8 : ¬ ForcesMonoSums 2 8 := by
  intro h
  obtain ⟨A, hA, hmono⟩ := h {1, 2, 4, 8} (by decide)
  revert hA hmono
  revert A
  decide +kernel

theorem yes9 : ForcesMonoSums 2 9 := by
  unfold ForcesMonoSums
  decide +kernel

theorem value_of (k n : ℕ) (hn : ForcesMonoSums k n) (hlt : ∀ N < n, ¬ ForcesMonoSums k N) :
    folkmanNumber k = n := by
  apply le_antisymm (Nat.sInf_le hn)
  apply le_csInf ⟨n, hn⟩
  intro N hN
  by_contra hcon
  exact hlt N (by omega) hN

theorem f1 : folkmanNumber 1 = 1 := by
  apply value_of 1 1
  · unfold ForcesMonoSums
    decide
  · intro N hN
    have hN0 : N = 0 := by omega
    subst hN0
    intro h
    obtain ⟨A, hA, -⟩ := h ∅ (by simp)
    simp only [Finset.mem_powersetCard] at hA
    have hA0 : A = ∅ := Finset.subset_empty.1 (by simpa using hA.1)
    have hc := hA.2
    rw [hA0, Finset.card_empty] at hc
    exact absurd hc (by norm_num)

theorem f2 : folkmanNumber 2 = 9 := by
  apply value_of 2 9 yes9
  intro N hN h
  exact not8 (mono_le 2 N 8 h (by omega))

end E531Pf

theorem OMA.solution : type_of% @OMA.S_erdos_531_c2.main :=
  ⟨E531Pf.mono, E531Pf.f1, E531Pf.f2⟩
