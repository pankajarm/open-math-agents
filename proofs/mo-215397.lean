import OMAStatements.S_mo_215397
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_215397.main := by
  intro Model Sent Sat isFO T T' g hsub models entails cons indep
  have h1 : cons → indep → ¬ ∃ φ ∈ isFO, ∀ M ∈ models T, Sat M φ ↔ Sat M g := by
    rintro hc ⟨M, hM, hng⟩ ⟨φ, hφ, heq⟩
    have hent : entails (insert g T) φ := by
      intro N hN
      have hN' : N ∈ models T := fun θ hθ => hN θ (Set.mem_insert_of_mem _ hθ)
      exact (heq N hN').2 (hN g (Set.mem_insert _ _))
    have := hc φ hφ hent M hM
    have hMT : M ∈ models T := fun θ hθ => hM θ (hsub hθ)
    exact hng ((heq M hMT).1 this)
  refine ⟨h1, ?_, ?_⟩
  · rintro hc ⟨M, hM, hng⟩ ⟨Φ, hΦ, heq⟩
    have hMT : M ∈ models T := fun θ hθ => hM θ (hsub hθ)
    have hMΦ : M ∈ models (T ∪ Φ) := by
      intro θ hθ
      rcases hθ with hθ | hθ
      · exact hMT θ hθ
      · have hent : entails (insert g T) θ := by
          intro N hN
          have : N ∈ models (T ∪ Φ) := heq ▸ hN
          exact this θ (Or.inr hθ)
        exact hc θ (hΦ hθ) hent M hM
    rw [heq] at hMΦ
    exact hng (hMΦ g (Set.mem_insert _ _))
  · intro hex hi hc
    exact h1 hc hi hex
