import OMAStatements.S_mo_207544

open OMA.S_mo_207544

theorem OMA.solution : type_of% @OMA.S_mo_207544.main := by
  intro R A _ _ _ n _ e₀ hn σ hσ
  have hcf : ∀ (G : Matrix.SpecialLinearGroup (Fin n) A) (p : PushforwardPairing R A n) v w,
      changeFrame G p v w = p (G.toLin' v) (G.toLin' w) := fun _ _ _ _ => rfl
  have hdir : ∀ (G : Matrix.SpecialLinearGroup (Fin n) A) (p : PushforwardPairing R A n),
      Compatible σ p → Compatible σ (changeFrame G p) := by
    intro G p hp
    refine ⟨fun a v w => ?_, fun v w => ?_⟩
    · rw [hcf, hcf, LinearEquiv.map_smul, hp.1, LinearEquiv.map_smul]
    · rw [hcf, hcf, hp.2]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, -, hp⟩
    haveI : Module.Free R A := Module.Free.of_equiv e₀.symm
    haveI : Module.Finite R A := Module.Finite.equiv e₀.symm
    have hA : Module.finrank R A = 2 := by
      rw [e₀.finrank_eq, Module.finrank_fin_fun]
    have hV : Module.finrank R (Fin n → A) = n * 2 := by
      rw [Module.finrank_pi_fintype]
      simp [hA]
    have := (LinearEquiv.ofBijective p hp).finrank_eq
    rw [Module.finrank_linearMap, hV, hA] at this
    omega
  · exact ⟨(Pi.basisFun A (Fin n)).toDualEquiv.toLinearMap,
      (Pi.basisFun A (Fin n)).toDualEquiv.bijective⟩
  · intro G p q
    refine ⟨⟨?_, ?_⟩, ⟨?_, hdir G p⟩⟩
    · rintro rfl v w
      rfl
    · intro h
      exact LinearMap.ext₂ h
    · intro hc
      have hinv := hdir G⁻¹ _ hc
      have hGG : ∀ v, G.toLin' (G⁻¹.toLin' v) = v := fun v => G.toLin'.apply_symm_apply v
      have heq : changeFrame G⁻¹ (changeFrame G p) = p := by
        apply LinearMap.ext₂
        intro v w
        rw [hcf, hcf, hGG, hGG]
      rwa [heq] at hinv
