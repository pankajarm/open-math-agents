import OMAStatements.S_mo_433010
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by
  intro A _ chars
  have hset : chars = {g : A → ZMod 2 | ∀ a b, g (a + b) = g a + g b ∧ g (a * b) = g a * g b} := by
    ext g
    constructor
    · rintro ⟨f, rfl⟩ a b
      exact ⟨map_add f a b, map_mul f a b⟩
    · intro hg
      refine ⟨{ toFun := g, map_mul' := fun a b => (hg a b).2,
                map_zero' := ?_, map_add' := fun a b => (hg a b).1 }, rfl⟩
      have h := (hg 0 0).1
      simp only [add_zero] at h
      have : g 0 + g 0 = g 0 + 0 := by rw [← h, add_zero]
      exact add_left_cancel this
  have hcl : IsClosed chars := by
    rw [hset]
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    refine IsClosed.inter ?_ ?_
    · have hc : Continuous fun x : A → ZMod 2 => x a + x b :=
        by
          have h1 : Continuous fun x : A → ZMod 2 => (x a, x b) := (continuous_apply a).prodMk (continuous_apply b)
          have h2 : Continuous fun q : ZMod 2 × ZMod 2 => q.1 + q.2 := continuous_of_discreteTopology
          exact h2.comp h1
      exact isClosed_eq (continuous_apply _) hc
    · have hc : Continuous fun x : A → ZMod 2 => x a * x b :=
        by
          have h1 : Continuous fun x : A → ZMod 2 => (x a, x b) := (continuous_apply a).prodMk (continuous_apply b)
          have h2 : Continuous fun q : ZMod 2 × ZMod 2 => q.1 * q.2 := continuous_of_discreteTopology
          exact h2.comp h1
      exact isClosed_eq (continuous_apply _) hc
  refine ⟨hcl, hcl.isCompact, ?_⟩
  intro f g hfg
  have hk : ∀ a, f a = 0 ↔ g a = 0 := fun a => by
    have := congrArg (fun s : Set A => a ∈ s) hfg
    simpa using this
  ext a
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 (f a) with h | h <;> rcases h2 (g a) with h' | h'
  · rw [h, h']
  · exact absurd ((hk a).1 h) (by rw [h']; decide)
  · exact absurd ((hk a).2 h') (by rw [h]; decide)
  · rw [h, h']
