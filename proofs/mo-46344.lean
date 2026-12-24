import OMAStatements.S_mo_46344
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_46344.main := by
  intro A B C _ _ _ T
  have key : ∀ x, T.del6 (T.stack5 x) = x + T.stack4 (T.del5 x) := by
    apply T.generate
    · simp
    · exact T.deleteTop
    · intro x y hx hy
      simp only [map_add, hx, hy]
      abel
    · intro x hx
      simp only [map_neg, hx]
      abel
  have two5 : ∀ x : B, OMA.S_mo_46344.Two x → OMA.S_mo_46344.Two (T.del5 x) := by
    intro x hx
    unfold OMA.S_mo_46344.Two at *
    rw [← map_add, hx, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have inv : ∀ x : B, OMA.S_mo_46344.Two x → T.del6 (T.stack5 x) = x := by
      intro x hx
      rw [key, h _ (two5 x hx), map_zero, add_zero]
    refine ⟨fun x hx => ⟨?_, inv x hx⟩, fun x y hx hy hxy => ?_⟩
    · unfold OMA.S_mo_46344.Two at *
      rw [← map_add, hx, map_zero]
    · rw [← inv x hx, ← inv y hy, hxy]
  · intro x hx hne h0
    have k := key x
    rw [h0, map_zero] at k
    have e : T.stack4 (T.del5 x) = x := by
      have hx' : x + x = 0 := hx
      exact add_left_cancel (k.symm.trans hx'.symm)
    refine ⟨T.del5 x, two5 x hx, ?_, e⟩
    intro hz
    apply hne
    rw [← e, hz, map_zero]
  · intro U V F _ _ _ r s l h x hx f
    have k : ∀ x, s (T.stack5 x) = l (r x) := by
      apply T.generate
      · simp
      · exact h
      · intro x y hx hy
        simp only [map_add, hx, hy]
      · intro x hx
        simp only [map_neg, hx]
    rw [k, hx, map_zero, map_zero]
