import OMAStatements.S_mo_169066
import Mathlib
-- Credit: @pankajarm

theorem OMA.x202_inf (U : Ultrafilter ℕ) (hU : ∀ n : ℕ, ({n} : Set ℕ) ∉ U) (A : Set ℕ)
    (hA : A ∈ U) : A.Infinite := by
  intro hfin
  have : A = ⋃ n ∈ A, ({n} : Set ℕ) := by ext; simp
  rw [this, Ultrafilter.finite_biUnion_mem_iff hfin] at hA
  obtain ⟨n, -, hn⟩ := hA
  exact hU n hn

open OMA.S_mo_169066 in
theorem OMA.solution : type_of% @OMA.S_mo_169066.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨subset_rfl, subset_rfl, fun x _ h => absurd ‹_› h⟩
  · rintro p q r ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨k1.trans h1, h2.trans k2, fun x hx hr => ?_⟩
    by_cases hq : x ∈ q.1.1
    · exact k3 x hq hr
    · exact k2 (h3 x hx hq)
  · rintro p q ⟨h1, h2, -⟩ ⟨k1, k2, -⟩
    exact Subtype.ext (Prod.ext (Finset.Subset.antisymm k1 h1) (Set.Subset.antisymm h2 k2))
  · intro U hU p q hs hp hq
    have hmem : p.1.2 ∩ q.1.2 ∈ U := U.toFilter.inter_mem hp hq
    refine ⟨⟨(p.1.1, p.1.2 ∩ q.1.2), OMA.x202_inf U hU _ hmem,
      fun x hx y hy => p.2.2 x hx y hy.1⟩, hmem, ?_, ?_⟩
    · exact ⟨subset_rfl, Set.inter_subset_left, fun x _ h => absurd ‹_› h⟩
    · refine ⟨?_, Set.inter_subset_right, fun x hx h => absurd (hs ▸ hx) h⟩
      exact hs ▸ subset_rfl
