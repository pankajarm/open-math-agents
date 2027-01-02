import OMAStatements.S_mo_43471_c2

open OMA.S_mo_43471_c2

theorem OMA.solution : type_of% @OMA.S_mo_43471_c2.main := by
  intro I K _ _ _
  constructor
  · intro M _ _ y hy
    have cover : ∑ i : I, delta K i = 1 := by
      funext j
      simp [Finset.sum_apply,delta]
    refine ⟨∑ i, y i,?_,?_⟩
    · intro i
      rw [Finset.smul_sum,Finset.sum_eq_single i]
      · exact hy i
      · intro j _ h
        have hz : delta K i * delta K j = 0 := by
          funext k
          by_cases hki : k = i
          · subst k; simp [delta,Ne.symm h]
          · simp [delta,hki]
        rw [← hy j,← mul_smul,hz,zero_smul]
      · simp
    · intro x hx
      calc
        x = (∑ i : I, delta K i) • x := by rw [cover,one_smul]
        _ = ∑ i, y i := by simp only [Finset.sum_smul,hx]
  · intro V W _ _ _ _
    let assemble (f : ∀ i, V i →ₗ[K] W i) : (∀ i, V i) →ₗ[I → K] (∀ i, W i) :=
      { toFun := fun x i => f i (x i)
        map_add' := fun x y => funext fun i => map_add (f i) _ _
        map_smul' := fun r x => funext fun i => map_smul (f i) (r i) _ }
    let extract (F : (∀ i, V i) →ₗ[I → K] (∀ i, W i)) (i : I) : V i →ₗ[K] W i :=
      { toFun := fun u => F (Pi.single i u) i
        map_add' := by
          intro u v
          rw [Pi.single_add,map_add]
          rfl
        map_smul' := by
          intro a u
          have eq : Pi.single i (a • u) = (fun _ : I => a) • (Pi.single i u : ∀ j, V j) := by
            funext j
            by_cases h : j = i
            · subst j; simp
            · simp [Pi.single_eq_of_ne h]
          rw [eq,map_smul]
          rfl }
    refine ⟨⟨assemble,extract,?_,?_⟩,fun _ _ _ => rfl⟩
    · intro f
      funext i
      apply LinearMap.ext
      intro u
      change f i (Pi.single i u i) = f i u
      simp
    · intro F
      apply LinearMap.ext
      intro x
      funext i
      change F (Pi.single i (x i)) i = F x i
      have eq : Pi.single i (x i) = delta K i • x := by
        funext j
        by_cases h : j = i
        · subst j; simp [delta]
        · simp [Pi.single_eq_of_ne h,delta,h]
      rw [eq,map_smul]
      change delta K i i • F x i = F x i
      simp [delta]
