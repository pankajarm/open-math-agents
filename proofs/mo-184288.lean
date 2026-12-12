import OMAStatements.S_mo_184288
import Mathlib
-- Credit: @pankajarm
namespace OMA.X184288

open OMA.S_mo_184288

theorem compl_fd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : Submodule ℂ E)
    (hF : FiniteDimensional ℂ F) : S_mo_184288.IsComplemented F := by
  obtain ⟨g, hg⟩ := Submodule.ClosedComplemented.of_finiteDimensional F
  refine ⟨F.subtypeL.comp g, ?_, ?_, ?_⟩
  · intro x
    show ((g ((g x : F) : E)) : E) = g x
    rw [hg]
  · intro x
    exact (g x).2
  · intro z hz
    show ((g z : F) : E) = z
    exact congrArg Subtype.val (hg ⟨z, hz⟩)

theorem compl_sup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Z₁ Z₂ : Submodule ℂ E)
    (h1 : S_mo_184288.IsComplemented Z₁) (h2 : FiniteDimensional ℂ Z₂) : S_mo_184288.IsComplemented (Z₁ ⊔ Z₂) := by
  obtain ⟨P, hPP, hPZ, hPf⟩ := h1
  let W : Submodule ℂ E := Z₂.map (ContinuousLinearMap.id ℂ E - P).toLinearMap
  obtain ⟨Q, -, hQW, hQf⟩ := compl_fd W inferInstance
  have hWs : ∀ w ∈ W, w ∈ Z₁ ⊔ Z₂ := by
    rintro w ⟨z, hz, rfl⟩
    have : z - P z ∈ Z₁ ⊔ Z₂ :=
      Submodule.sub_mem _ (Submodule.mem_sup_right hz) (Submodule.mem_sup_left (hPZ z))
    simpa using this
  let R : E →L[ℂ] E := P + Q.comp (ContinuousLinearMap.id ℂ E - P)
  have hR : ∀ x, R x = P x + Q (x - P x) := fun x => rfl
  have hRmem : ∀ x, R x ∈ Z₁ ⊔ Z₂ := fun x => by
    rw [hR]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hPZ x)) (hWs _ (hQW _))
  have hRfix : ∀ x ∈ Z₁ ⊔ Z₂, R x = x := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have hb' : b - P b ∈ W := ⟨b, hb, by simp⟩
    have key : (a + b) - P (a + b) = b - P b := by rw [map_add, hPf a ha]; abel
    rw [hR, key, hQf _ hb', map_add, hPf a ha]
    abel
  exact ⟨R, fun x => hRfix _ (hRmem x), hRmem, hRfix⟩

theorem split {H₀ X : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (T : H₀ →L[ℂ] X) (ε : ℝ)
    (hT : IsFiniteRankApprox T) (hε : 0 < ε) :
    ∃ K₁ K₂ : Submodule ℂ H₀, IsClosed (K₁ : Set H₀) ∧ FiniteDimensional ℂ K₂ ∧ K₁ ⊔ K₂ = ⊤ ∧
      ∀ u ∈ K₁, ‖T u‖ ≤ ε * ‖u‖ := by
  obtain ⟨F, hF, hTF⟩ := hT ε hε
  let K : Submodule ℂ H₀ := LinearMap.ker F.toLinearMap
  have hK : IsClosed (K : Set H₀) := F.isClosed_ker
  haveI : CompleteSpace K := hK.completeSpace_coe
  refine ⟨K, Kᗮ, hK, ?_, Submodule.sup_orthogonal_of_hasOrthogonalProjection, ?_⟩
  · let f : Kᗮ →ₗ[ℂ] LinearMap.range F.toLinearMap :=
      F.toLinearMap.rangeRestrict.comp Kᗮ.subtype
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have h1 : (u : H₀) ∈ K := by
        have h0 : F u = 0 := by simpa [f] using congrArg Subtype.val hu
        exact LinearMap.mem_ker.2 h0
      have h3 : (u : H₀) = 0 :=
        (Submodule.mem_bot ℂ).1 ((Submodule.orthogonal_disjoint K).le_bot ⟨h1, u.2⟩)
      exact Subtype.ext h3
    exact FiniteDimensional.of_injective f hf
  · intro u hu
    have h0 : F u = 0 := hu
    simpa [h0] using hTF u

theorem part1 {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Z : Submodule ℂ (H × X)) (ε : ℝ) (hZ : IsClosed (Z : Set (H × X))) (hε : ε < 1)
    (hb : ∀ z ∈ Z, ‖z.2‖ ≤ ε * ‖z‖) :
    ∃ P : (H × X) →L[ℂ] (H × X),
      (∀ w, P (P w) = P w) ∧ (∀ w, P w ∈ Z) ∧ (∀ z ∈ Z, P z = z) ∧ (∀ w, ‖P w‖ ≤ ‖w‖) := by
  have hn : ∀ z ∈ Z, ‖z‖ = ‖z.1‖ := by
    intro z hz
    have h := hb z hz
    rw [Prod.norm_def] at h ⊢
    have h2 : ‖z.2‖ ≤ ‖z.1‖ := by
      by_contra hc
      push Not at hc
      rw [max_eq_right hc.le] at h
      have : 0 < ‖z.2‖ := lt_of_le_of_lt (norm_nonneg _) hc
      nlinarith
    exact max_eq_left h2
  haveI : CompleteSpace Z := hZ.completeSpace_coe
  let φ : Z →ₗᵢ[ℂ] H :=
    { toLinearMap := (LinearMap.fst ℂ H X).comp Z.subtype
      norm_map' := fun z => (hn z z.2).symm }
  let Y : Submodule ℂ H := LinearMap.range φ.toLinearMap
  have hYc : IsComplete (Y : Set H) := by
    have : (Y : Set H) = φ '' Set.univ := by
      rw [Set.image_univ]; rfl
    rw [this, LinearIsometry.isComplete_image_iff]
    exact isComplete_univ
  haveI : CompleteSpace Y := hYc.completeSpace_coe
  let eq : Z ≃ₗ[ℂ] Y := LinearEquiv.ofInjective φ.toLinearMap φ.injective
  have heq : ∀ y : Y, ‖eq.symm y‖ = ‖y‖ := by
    intro y
    have h1 : ((eq (eq.symm y) : Y) : H) = φ (eq.symm y) := LinearEquiv.ofInjective_apply _ _
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [← φ.norm_map, ← h1]
    rfl
  let gL : Y →L[ℂ] Z := eq.symm.toLinearMap.mkContinuous 1 (fun y => by
    rw [one_mul]; exact (heq y).le)
  let P : (H × X) →L[ℂ] (H × X) :=
    Z.subtypeL.comp (gL.comp (Y.orthogonalProjectionOnto.comp (ContinuousLinearMap.fst ℂ H X)))
  have hP : ∀ w, P w = ((eq.symm (Y.orthogonalProjectionOnto w.1) : Z) : H × X) := fun w => rfl
  have hfix : ∀ z ∈ Z, P z = z := by
    intro z hz
    have hmem : z.1 ∈ Y := ⟨⟨z, hz⟩, rfl⟩
    have hy : (⟨z.1, hmem⟩ : Y) = eq ⟨z, hz⟩ := by
      apply Subtype.ext
      simp only [eq]
      rfl
    rw [hP]
    have h3 : Y.orthogonalProjectionOnto z.1 = ⟨z.1, hmem⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Y) ⟨z.1, hmem⟩
    rw [h3, hy, LinearEquiv.symm_apply_apply]
  have hmem : ∀ w, P w ∈ Z := fun w => (gL _).2
  refine ⟨P, fun w => hfix _ (hmem w), hmem, hfix, fun w => ?_⟩
  rw [hP]
  calc ‖((eq.symm (Y.orthogonalProjectionOnto w.1) : Z) : H × X)‖
      = ‖eq.symm (Y.orthogonalProjectionOnto w.1)‖ := rfl
    _ = ‖Y.orthogonalProjectionOnto w.1‖ := heq _
    _ ≤ ‖w.1‖ := Submodule.norm_orthogonalProjectionOnto_apply_le Y _
    _ ≤ ‖w‖ := norm_fst_le w

theorem part4 {H H₀ X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Z : Submodule ℂ (H × X)) (e : H₀ ≃L[ℂ] Z) (hZ : IsClosed (Z : Set (H × X)))
    (hT : IsFiniteRankApprox
      ((ContinuousLinearMap.snd ℂ H X).comp (Z.subtypeL.comp e.toContinuousLinearMap))) :
    S_mo_184288.IsComplemented Z := by
  obtain ⟨c, hc, hcb⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ z : Z, ‖e.symm z‖ ≤ c * ‖z‖ :=
    ⟨‖(e.symm : Z →L[ℂ] H₀)‖, ContinuousLinearMap.opNorm_nonneg _, fun z => (e.symm : Z →L[ℂ] H₀).le_opNorm z⟩
  set ε : ℝ := 1 / (2 * (c + 1)) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨K₁, K₂, hK₁, hK₂, hsup, hb⟩ := split _ ε hT hε
  let f : H₀ →ₗ[ℂ] (H × X) := (Z.subtypeL.comp e.toContinuousLinearMap).toLinearMap
  let Z₁ := K₁.map f
  let Z₂ := K₂.map f
  have hrange : LinearMap.range f = Z := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      exact (e u).2
    · intro z hz
      exact ⟨e.symm ⟨z, hz⟩, by simp [f]⟩
  have hZ12 : Z₁ ⊔ Z₂ = Z := by
    rw [← Submodule.map_sup, hsup, Submodule.map_top, hrange]
  have hZ1c : IsClosed (Z₁ : Set (H × X)) := by
    have hcm : IsClosedMap (fun u : H₀ => ((e u : Z) : H × X)) :=
      hZ.isClosedEmbedding_subtypeVal.isClosedMap.comp e.toHomeomorph.isClosedMap
    have : (Z₁ : Set (H × X)) = (fun u : H₀ => ((e u : Z) : H × X)) '' K₁ := by
      simp [Z₁, f]
    rw [this]
    exact hcm _ hK₁
  have hZ1b : ∀ z ∈ Z₁, ‖z.2‖ ≤ (ε * c) * ‖z‖ := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 := hb u hu
    have h2 : ‖u‖ ≤ c * ‖f u‖ := by
      have := hcb (e u)
      rw [e.symm_apply_apply] at this
      exact this
    calc ‖(f u).2‖ = ‖((ContinuousLinearMap.snd ℂ H X).comp
          (Z.subtypeL.comp e.toContinuousLinearMap)) u‖ := rfl
      _ ≤ ε * ‖u‖ := h1
      _ ≤ ε * (c * ‖f u‖) := by gcongr
      _ = (ε * c) * ‖f u‖ := by ring
  have hεc : ε * c < 1 := by
    rw [hε_def, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  obtain ⟨P, hPP, hPZ, hPf, -⟩ := part1 Z₁ (ε * c) hZ1c hεc hZ1b
  have := compl_sup Z₁ Z₂ ⟨P, hPP, hPZ, hPf⟩ inferInstance
  rwa [hZ12] at this

theorem solution' : type_of% @OMA.S_mo_184288.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H X _ _ _ _ _ _ Z ε hZ hε hb
    exact part1 Z ε hZ hε hb
  · intro E _ _ F hF
    exact compl_fd F hF
  · intro E _ _ Z₁ Z₂ h1 h2
    exact compl_sup Z₁ Z₂ h1 h2
  · intro H₀ X _ _ _ _ _ T ε hT hε
    exact split T ε hT hε
  · intro H H₀ X _ _ _ _ _ _ _ _ _ Z e hZ hT
    exact part4 Z e hZ hT

end OMA.X184288

theorem OMA.solution : type_of% @OMA.S_mo_184288.main := OMA.X184288.solution'
