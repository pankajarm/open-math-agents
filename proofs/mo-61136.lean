import OMAStatements.S_mo_61136

open OMA.S_mo_61136

lemma W46_ne_zero {d m : ℕ} (w : Fin m → Coord d) (hw : LinearIndependent ℝ w) :
    exteriorPower.ιMulti ℝ m w ≠ 0 := by
  let bs := Module.Basis.span hw
  have hext : ∀ j, ∃ g : Module.Dual ℝ (Coord d),
      g.comp (Submodule.span ℝ (Set.range w)).subtype = bs.coord j :=
    fun j => LinearMap.exists_extend (bs.coord j)
  choose f hf using hext
  have hfw : ∀ i j, f j (w i) = if i = j then 1 else 0 := by
    intro i j
    have h1 := congrArg (fun g => g (bs i)) (hf j)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self] at h1
    rw [Module.Basis.span_apply] at h1
    rw [h1, Finsupp.single_apply]
  intro h0
  have := congrArg (exteriorPower.alternatingMapToDual ℝ (Coord d) m f) h0
  rw [exteriorPower.alternatingMapToDual_apply_ιMulti, map_zero] at this
  have hM : (Matrix.of (fun i j => f j (w i)) : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    ext i j
    simp [hfw, Matrix.one_apply]
  rw [hM, Matrix.det_one] at this
  exact one_ne_zero this

theorem OMA.solution : type_of% @OMA.S_mo_61136.main := by
  refine ⟨?_, ?_⟩
  · intro d k P hk
    let b : Module.Basis (Fin k) ℝ P := Module.finBasisOfFinrankEq ℝ P hk
    refine ⟨b, ?_⟩
    intro v z
    have hv : LinearIndependent ℝ v := b.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
    have hspan : Submodule.span ℝ (Set.range v) = P := by
      have : Set.range v = P.subtype '' Set.range b := by
        rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    have hz : z = exteriorPower.map k P.subtype (exteriorPower.ιMulti ℝ k (fun i => b i)) := by
      show exteriorPower.ιMulti ℝ k v = _
      rw [exteriorPower.map_apply_ιMulti]
      rfl
    have hz0 : z ≠ 0 := W46_ne_zero v hv
    have hdeg : ∀ (j : ℕ) (ω : Form d j), ω.compLinearMap P.subtype = 0 ↔
        ∀ s : Fin j → Fin k, Function.Injective s →
          exteriorPower.alternatingMapLinearEquiv ω (exteriorPower.ιMulti ℝ j (v ∘ s)) = 0 := by
      intro j ω
      simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      constructor
      · intro h s _
        have := congrArg (fun g : AlternatingMap ℝ P ℝ (Fin j) => g (fun i => b (s i))) h
        simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.zero_apply] at this
        exact this
      · intro h
        apply b.ext_alternating
        intro s hs
        simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.zero_apply]
        exact h s hs
    refine ⟨hz0, ?_, ?_, hdeg, ?_⟩
    · apply le_antisymm
      · rintro _ ⟨t, rfl⟩
        have hb0 : exteriorPower.ιMulti ℝ k (fun i => b i) ≠ 0 := by
          intro h; apply hz0; rw [hz, h, map_zero]
        have hrank : Module.finrank ℝ (⋀[ℝ]^k P) = 1 := by
          rw [exteriorPower.finrank_eq, hk, Nat.choose_self]
        obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hb0).mp hrank t
        rw [map_smul, ← hz]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact ⟨exteriorPower.ιMulti ℝ k (fun i => b i), hz.symm⟩
    · ext x
      have key : ExteriorAlgebra.ι ℝ x * (z : ExteriorAlgebra ℝ (Coord d)) =
          ((exteriorPower.ιMulti ℝ (k + 1) (Fin.cons x v : Fin (k + 1) → Coord d) :
            ⋀[ℝ]^(k+1) (Coord d)) : ExteriorAlgebra ℝ (Coord d)) := by
        show ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ιMulti ℝ k v =
          ExteriorAlgebra.ιMulti ℝ (k + 1) (Fin.cons x v : Fin (k + 1) → Coord d)
        rw [ExteriorAlgebra.ιMulti_succ_apply]
        rfl
      show ExteriorAlgebra.ι ℝ x * (z : ExteriorAlgebra ℝ (Coord d)) = 0 ↔ x ∈ P
      rw [key, Submodule.coe_eq_zero]
      constructor
      · intro h0
        by_contra hx
        exact W46_ne_zero _ (hv.finCons (by rwa [hspan])) h0
      · intro hx
        exact AlternatingMap.map_linearDependent _ _
          (fun hli => (linearIndependent_finCons.mp hli).2 (by rwa [hspan]))
    · intro ω
      rw [hdeg k ω]
      constructor
      · intro h
        exact h id Function.injective_id
      · intro h s hs
        let σ : Equiv.Perm (Fin k) := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hs)
        have e : v ∘ s = v ∘ σ := rfl
        simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at h ⊢
        rw [e, AlternatingMap.map_perm]
        have h' : ω v = 0 := by
          rw [← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; exact h
        rw [h', smul_zero]
  · intro u x hu hcd
    let Φ : Fin 5 → Coord 2 → ℝ := fun m y => firstJet u y m
    have hdiff : ∀ m, DifferentiableAt ℝ (Φ m) x := by
      intro m
      fin_cases m
      · exact (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x).differentiableAt
      · exact (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).differentiableAt
      · exact hu
      · exact hcd 0
      · exact hcd 1
    let D : Fin 2 → Coord 5 := fun i => fderiv ℝ (firstJet u) x (Pi.single i 1)
    have hJd : DifferentiableAt ℝ (firstJet u) x := differentiableAt_pi.mpr hdiff
    have hD : ∀ i m, D i m = fderiv ℝ (Φ m) x (Pi.single i 1) := by
      intro i m
      have := fderiv_apply (𝕜 := ℝ) hJd m
      simp only [Φ, this, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, D]
    have hproj : ∀ (i : Fin 2) (c : Fin 2), fderiv ℝ (fun y : Coord 2 => y c) x (Pi.single i 1) =
        if i = c then 1 else 0 := by
      intro i c
      rw [(hasFDerivAt_apply (𝕜 := ℝ) c x).fderiv]
      simp only [ContinuousLinearMap.proj_apply]
      by_cases h : i = c
      · subst h; simp
      · simp [Pi.single_apply, h, Ne.symm h]
    have v00 : D 0 0 = 1 := by rw [hD]; exact (hproj 0 0).trans (by simp)
    have v01 : D 0 1 = 0 := by rw [hD]; exact (hproj 0 1).trans (by simp)
    have v10 : D 1 0 = 0 := by rw [hD]; exact (hproj 1 0).trans (by simp)
    have v11 : D 1 1 = 1 := by rw [hD]; exact (hproj 1 1).trans (by simp)
    have v03 : D 0 3 = coordinateDeriv 0 (coordinateDeriv 0 u) x := by rw [hD]; rfl
    have v14 : D 1 4 = coordinateDeriv 1 (coordinateDeriv 1 u) x := by rw [hD]; rfl
    have hJ : jetBivector u x = exteriorPower.ιMulti ℝ 2 D := rfl
    refine ⟨?_, ?_⟩
    · intro h0
      have := congrArg (exteriorPower.alternatingMapToDual ℝ (Coord 5) 2
        ![LinearMap.proj 0, LinearMap.proj 1]) h0
      rw [hJ, exteriorPower.alternatingMapToDual_apply_ιMulti, map_zero, Matrix.det_fin_two] at this
      simp [v00, v01, v10, v11] at this
    · rw [laplacePairing, LinearMap.add_apply, hJ, exteriorPower.alternatingMapToDual_apply_ιMulti,
        exteriorPower.alternatingMapToDual_apply_ιMulti, Matrix.det_fin_two, Matrix.det_fin_two]
      simp [v00, v01, v10, v11, v03, v14]
