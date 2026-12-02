import OMAStatements.S_mo_470893
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_470893.main := by
  intro G A _ _ α f
  constructor
  · intro hf
    let s : G →* (Multiplicative A ⋊[α] G) :=
      { toFun := fun g => ⟨Multiplicative.ofAdd (f g), g⟩
        map_one' := by
          have h1 := hf 1 1
          simp only [mul_one, map_one, MulAut.one_apply, toAdd_ofAdd] at h1
          have : f 1 = 0 := by
            have := congrArg (fun t => t + -f 1) h1
            simpa [add_assoc] using this.symm
          ext <;> simp [this]
        map_mul' := by
          intro g h
          ext
          · simp only [SemidirectProduct.mul_left]
            apply Multiplicative.toAdd.injective
            simp [hf g h]
          · simp }
    refine ⟨s, ⟨?_, fun g => rfl⟩, ?_⟩
    · ext g; rfl
    · rintro t ⟨h1, h2⟩
      ext g
      · apply Multiplicative.toAdd.injective
        simp [s, h2 g]
      · have := congrArg (fun φ => φ g) h1
        simpa [s] using this
  · rintro ⟨s, ⟨h1, h2⟩, -⟩ g h
    have hr : ∀ g, (s g).right = g := fun g => by
      have := congrArg (fun φ => φ g) h1
      simpa using this
    have := congrArg (fun p => Multiplicative.toAdd (SemidirectProduct.left p)) (s.map_mul g h)
    simp only [SemidirectProduct.mul_left, hr, toAdd_mul] at this
    rw [h2, h2] at this
    rw [this]
    congr 3
    apply Multiplicative.toAdd.injective
    simp [h2]
