import OMAStatements.S_arxiv_2601_00674_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00674_c2.main := by
  intro M A B C D _ _ _ _ _ ρA ρB ρC ρD ι₁ ι₂ ι₃ h₁ h₂ h₃ e₁ e₂ e₃ gen
  have lift : ∀ x : A, ∃ c : C, ι₃ c = ι₂ (ι₁ x) := by
    intro x
    obtain ⟨z, t, k, hk, sep⟩ := gen x
    induction k generalizing x with
    | zero =>
      rw [Function.iterate_zero_apply] at hk
      exact ⟨0, by rw [hk, map_zero, map_zero, map_zero]⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      obtain ⟨c,hc⟩ := ih (ρA z x - ρA t x) hk
      rw [map_sub, e₁, e₁, map_sub, e₂, e₂] at hc
      exact sep _ ⟨c, hc⟩
  let l (x : A) := Classical.choose (lift x)
  have el (x) : ι₃ (l x) = ι₂ (ι₁ x) := Classical.choose_spec (lift x)
  let f : A →+ C :=
    { toFun := l
      map_zero' := h₃ (by rw [el, map_zero, map_zero, map_zero])
      map_add' := fun x y => h₃ (by rw [el, map_add, map_add, map_add, el, el]) }
  have eqn (x : A) : ι₃ (f x) = ι₂ (ι₁ x) := el x
  refine ⟨f, ⟨?_, ?_, eqn⟩, ?_⟩
  · intro x y h
    apply h₁
    apply h₂
    rw [← eqn, ← eqn, h]
  · intro g x
    apply h₃
    rw [eqn, e₁, e₂, e₃, eqn]
  · intro j hj
    apply AddMonoidHom.ext
    intro x
    exact h₃ ((hj.2.2 x).trans (eqn x).symm)
