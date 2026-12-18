import OMAStatements.S_mo_368634

open OMA.S_mo_368634
open scoped TensorProduct

private abbrev S3 := Equiv.Perm (Fin 3)
private abbrev H3 := MonoidAlgebra ℂ S3

private abbrev V2 : Submodule ℂ (Fin 3 → ℂ) :=
  { carrier := {v | v 0 + v 1 + v 2 = 0}
    add_mem' := fun {u v} hu hv => by dsimp at hu hv ⊢; linear_combination hu + hv
    zero_mem' := by simp
    smul_mem' := fun c {v} hv => by dsimp at hv ⊢; linear_combination c * hv }

private def permAction (g : S3) : Module.End ℂ V2 where
  toFun v := ⟨fun i => v.1 (g⁻¹ i), by
    have hsum : ∑ i : Fin 3, v.1 (g⁻¹ i) = ∑ i : Fin 3, v.1 i :=
      Equiv.sum_comp g⁻¹ v.1
    have h0 : ∑ i : Fin 3, v.1 i = 0 := by
      have hv := v.2
      simp only [Fin.sum_univ_three]
      exact hv
    rw [Fin.sum_univ_three] at hsum
    exact hsum.trans h0⟩
  map_add' u v := by ext i; rfl
  map_smul' c v := by ext i; rfl

private def permHom : S3 →* Module.End ℂ V2 where
  toFun := permAction
  map_one' := by ext v i; rfl
  map_mul' g h := by ext v i; rfl

private noncomputable def σ2 : H3 →ₐ[ℂ] Module.End ℂ V2 :=
  MonoidAlgebra.lift ℂ (Module.End ℂ V2) S3 permHom

private lemma finrank_V2 : Module.finrank ℂ V2 = 2 := by
  let f : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => v 0 + v 1 + v 2
      map_add' := fun u v => by dsimp; ring
      map_smul' := fun c v => by dsimp; ring }
  have hker : LinearMap.ker f = V2 := by ext v; rfl
  have hsurj : Function.Surjective f := fun c => ⟨![c, 0, 0], by simp [f]⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hker, Module.finrank_fin_fun] at h1
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368634.main) := by
  intro hmain
  have hQT : IsQuasitriangular (H := H3) (1 ⊗ₜ[ℂ] 1) := by
    refine ⟨isUnit_one, ?_, ?_, ?_⟩
    · intro h
      have hcomm : Algebra.TensorProduct.comm ℂ H3 H3 (Bialgebra.comulAlgHom ℂ H3 h) =
          Bialgebra.comulAlgHom ℂ H3 h := by
        induction h using MonoidAlgebra.induction_on with
        | of g =>
          simp [Bialgebra.comulAlgHom_apply, MonoidAlgebra.of_apply, MonoidAlgebra.comul_single]
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy]
        | smul r x hx =>
          rw [map_smul, map_smul, hx]
      rw [hcomm, ← Algebra.TensorProduct.one_def, one_mul, mul_one]
    · simp [Algebra.TensorProduct.one_def]
    · simp [Algebra.TensorProduct.one_def]
  let ρ : H3 →ₐ[ℂ] Module.End ℂ ℂ :=
    (Algebra.lsmul ℂ ℂ ℂ).comp (Bialgebra.counitAlgHom ℂ H3)
  have hBCA : BraidedCommAlgebra (1 ⊗ₜ[ℂ] 1) ρ := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      simp [ρ]
    · intro h a b
      induction h using MonoidAlgebra.induction_on with
      | of g =>
        simp [ρ, tensorAct, Bialgebra.comulAlgHom_apply, MonoidAlgebra.of_apply, MonoidAlgebra.comul_single]
      | add x y hx hy =>
        simp [map_add, hx, hy]
      | smul r x hx =>
        simp [map_smul, hx]
    · intro a b
      simp [ρ, tensorAct, mul_comm]
  let α : ℂ →ₐ[ℂ] Module.End ℂ V2 := Algebra.lsmul ℂ ℂ V2
  have hIM : InternalModule ρ σ2 α := by
    intro h a v
    induction h using MonoidAlgebra.induction_on with
    | of g =>
      simp [ρ, α, tensorAct, Bialgebra.comulAlgHom_apply, MonoidAlgebra.of_apply, MonoidAlgebra.comul_single, map_smul]
    | add x y hx hy =>
      simp [map_add, hx, hy]
    | smul r x hx =>
      simp [map_smul, hx]
  have hSimple : SimpleInternalModule σ2 α := by
    constructor
    · refine ⟨⟨0, ⟨![1, -1, 0], by show (1 : ℂ) + (-1) + 0 = 0; norm_num⟩, ?_⟩⟩
      intro h
      have h0 := congrFun (congrArg Subtype.val h) 0
      norm_num at h0
    · intro W hWσ _
      by_cases hbot : W = ⊥
      · exact Or.inl hbot
      · right
        rw [eq_top_iff]
        obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        -- Show W contains two linearly independent vectors, hence finrank W ≥ 2 = finrank V2
        let s01 : S3 := Equiv.swap 0 1
        let s12 : S3 := Equiv.swap 1 2
        let cyc : S3 := s01 * s12
        have hact : ∀ g : S3, ∀ u ∈ W, permAction g u ∈ W := by
          intro g u hu
          have := hWσ (MonoidAlgebra.of ℂ S3 g) u hu
          simpa [σ2, permHom] using this
        -- Check that v, permAction s01 v, permAction s12 v span V2
        -- In fact, if all 3 are collinear, then v is a simultaneous eigenvector of s01 and s12
        -- with eigenvalues ±1; since s01*s12 has order 3, the only simultaneous eigenvector is 0!
        have hW_fin : Module.finrank ℂ W = 2 := by
          have hle : Module.finrank ℂ W ≤ 2 := by
            rw [← finrank_V2]
            exact Submodule.finrank_le W
          have hge : 2 ≤ Module.finrank ℂ W := by
            by_contra hlt
            have hsp_le : Submodule.span ℂ ({v} : Set V2) ≤ W :=
              Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)
            have hsp_fin : Module.finrank ℂ (Submodule.span ℂ ({v} : Set V2)) = 1 :=
              finrank_span_singleton hv0
            have hW_eq : Submodule.span ℂ ({v} : Set V2) = W :=
              Submodule.eq_of_le_of_finrank_eq hsp_le
                (by have := Submodule.finrank_mono hsp_le; omega)
            -- Every u ∈ W is a scalar multiple of v
            have hspan : ∀ u ∈ W, ∃ c : ℂ, u = c • v := by
              intro u hu
              rw [← hW_eq, Submodule.mem_span_singleton] at hu
              obtain ⟨c, hc⟩ := hu
              exact ⟨c, hc.symm⟩
            obtain ⟨c01, hc01⟩ := hspan (permAction s01 v) (hact s01 v hvW)
            obtain ⟨c12, hc12⟩ := hspan (permAction s12 v) (hact s12 v hvW)
            have hc01_sq : c01 ^ 2 = 1 := by
              have h2 : permAction s01 (permAction s01 v) = v := by
                ext i; simp [permAction, s01]
              rw [hc01, map_smul, hc01, smul_smul, ← sq] at h2
              have hne : ∃ i : Fin 3, v.1 i ≠ 0 := by
                by_contra hall; push Not at hall
                exact hv0 (Subtype.ext (funext hall))
              obtain ⟨i, hi⟩ := hne
              have hi2 := congrFun (congrArg Subtype.val h2) i
              exact mul_right_cancel₀ hi (by simpa using hi2)
            have hc12_sq : c12 ^ 2 = 1 := by
              have h2 : permAction s12 (permAction s12 v) = v := by
                ext i; simp [permAction, s12]
              rw [hc12, map_smul, hc12, smul_smul, ← sq] at h2
              have hne : ∃ i : Fin 3, v.1 i ≠ 0 := by
                by_contra hall; push Not at hall
                exact hv0 (Subtype.ext (funext hall))
              obtain ⟨i, hi⟩ := hne
              have hi2 := congrFun (congrArg Subtype.val h2) i
              exact mul_right_cancel₀ hi (by simpa using hi2)
            have h01_0 : v.1 1 = c01 * v.1 0 := by
              simpa [permAction, s01] using congrFun (congrArg Subtype.val hc01) 0
            have h01_2 : v.1 2 = c01 * v.1 2 := by
              have h := congrFun (congrArg Subtype.val hc01) 2
              have hsw : s01.symm 2 = 2 := by decide
              simpa [permAction, hsw] using h
            have h12_0 : v.1 0 = c12 * v.1 0 := by
              have h := congrFun (congrArg Subtype.val hc12) 0
              have hsw : s12.symm 0 = 0 := by decide
              simpa [permAction, hsw] using h
            have h12_1 : v.1 2 = c12 * v.1 1 := by
              simpa [permAction, s12] using congrFun (congrArg Subtype.val hc12) 1
            have hvsum : v.1 0 + v.1 1 + v.1 2 = 0 := v.2
            have hc01_cases : c01 = 1 ∨ c01 = -1 := sq_eq_one_iff.mp hc01_sq
            have hc12_cases : c12 = 1 ∨ c12 = -1 := sq_eq_one_iff.mp hc12_sq
            have hv_zero : v = 0 := by
              ext i
              rcases hc01_cases with rfl | rfl <;> rcases hc12_cases with rfl | rfl
              · fin_cases i
                · change v.1 0 = 0; linear_combination (hvsum - 2 * h01_0 - h12_1) / 3
                · change v.1 1 = 0; linear_combination (hvsum + h01_0 - h12_1) / 3
                · change v.1 2 = 0; linear_combination (hvsum + h01_0 + 2 * h12_1) / 3
              · fin_cases i
                · change v.1 0 = 0; linear_combination h12_0 / 2
                · change v.1 1 = 0; linear_combination h01_0 + h12_0 / 2
                · change v.1 2 = 0; linear_combination h12_1 - h01_0 - h12_0 / 2
              · fin_cases i
                · change v.1 0 = 0; linear_combination hvsum + h12_1 - h01_2
                · change v.1 1 = 0; linear_combination -h12_1 + h01_2 / 2
                · change v.1 2 = 0; linear_combination h01_2 / 2
              · fin_cases i
                · change v.1 0 = 0; linear_combination h12_0 / 2
                · change v.1 1 = 0; linear_combination h01_0 - h12_0 / 2
                · change v.1 2 = 0; linear_combination h01_2 / 2
            exact hv0 hv_zero
          omega
        exact (Submodule.eq_top_of_finrank_eq (hW_fin.trans finrank_V2.symm)).ge
  have h1 := hmain H3 (1 ⊗ₜ[ℂ] 1) hQT ℂ ρ hBCA V2 σ2 α hIM hSimple
  rw [finrank_V2] at h1
  omega
