import OMAStatements.S_mo_256288

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_256288.main := by
  refine ⟨fun R => ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_torsion_iff] at hx
    obtain ⟨a, ha⟩ := hx
    rw [Submodule.mem_bot]
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff a.2).mp ha
  · let R : CommRingCat.{0} := CommRingCat.of (Fin 2 → ℤ)
    let f : Spec R ⟶ Spec (CommRingCat.of ℤ) :=
      Spec.map (CommRingCat.ofHom (algebraMap ℤ (Fin 2 → ℤ)))
    refine ⟨Spec (CommRingCat.of ℤ), Spec R, f, inferInstance, ?_, ?_, ?_⟩
    · rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      exact RingHom.etale_algebraMap.mpr inferInstance
    · intro hopen
      have hmono : Mono f := inferInstance
      let g : Fin 2 → (Spec (CommRingCat.of ℤ) ⟶ Spec R) :=
        fun i => Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ => ℤ) i))
      have hcomp : g 0 ≫ f = g 1 ≫ f := by
        simp only [g, f, ← Spec.map_comp]
        congr 1
      have h1 := hmono.right_cancellation _ _ hcomp
      have h2 := Spec.map_injective h1
      have h3 := congrArg (fun φ => φ.hom (Pi.single 0 1 : Fin 2 → ℤ)) h2
      change (Pi.single 0 1 : Fin 2 → ℤ) 0 = (Pi.single 0 1 : Fin 2 → ℤ) 1 at h3
      simp at h3
    · let e : R ≃+* Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
      have hs : ∀ i : Fin 2, (Pi.single i 1 : Fin 2 → ℤ) ≠ 0 := by
        intro i h
        have := congrFun h i
        simp at this
      refine ⟨e (Pi.single 0 1), e (Pi.single 1 1), ?_, ?_, ?_⟩
      · exact (map_ne_zero_iff e e.injective).mpr (hs 0)
      · exact (map_ne_zero_iff e e.injective).mpr (hs 1)
      · rw [← map_mul]
        have : (Pi.single 0 1 : Fin 2 → ℤ) * Pi.single 1 1 = 0 := by
          funext i
          fin_cases i <;> simp
        rw [this, map_zero]
