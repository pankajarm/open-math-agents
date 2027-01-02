import OMAStatements.S_mo_59448_c2
import Mathlib

namespace W5P59448

open Module.End

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma findim [CompleteSpace H] (T : H →L[ℝ] H) (hT : IsCompactOperator T) (hinj : Function.Injective T) (μ : ℝ) :
    FiniteDimensional ℝ (eigenspace (T : Module.End ℝ H) μ) := by
  by_cases hμ : μ = 0
  · subst hμ
    have hbot : eigenspace (T : Module.End ℝ H) 0 = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [mem_eigenspace_iff, zero_smul] at hx
      rw [Submodule.mem_bot]
      apply hinj
      simpa using hx
    rw [hbot]
    infer_instance
  · exact ContinuousLinearMap.finite_dimensional_eigenspace hT μ hμ

lemma eig_inv (D : Submodule ℝ H) (A : D →ₗ[ℝ] H) (T : H →L[ℝ] H)
    (hTD : ∀ x : H, T x ∈ D) (hinj : Function.Injective T)
    (hAT : ∀ x : H, A ⟨T x, hTD x⟩ = x) (v : H) (hv : v ≠ 0) (μ : ℝ)
    (hTv : T v = μ • v) : μ ≠ 0 ∧ ∃ (hi : v ∈ D), A ⟨v, hi⟩ = μ⁻¹ • v := by
  have hμ : μ ≠ 0 := by
    intro h0
    apply hv
    apply hinj
    rw [hTv, h0, zero_smul, map_zero]
  have hv' : T (μ⁻¹ • v) = v := by
    rw [map_smul, hTv, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  refine ⟨hμ, hv' ▸ hTD (μ⁻¹ • v), ?_⟩
  have := hAT (μ⁻¹ • v)
  calc A ⟨v, _⟩ = A ⟨T (μ⁻¹ • v), hTD _⟩ := congrArg A (Subtype.ext hv'.symm)
    _ = μ⁻¹ • v := this

end W5P59448

open W5P59448 Module.End in
theorem OMA.solution : type_of% @OMA.S_mo_59448_c2.main := by
  intro H _ _ _ D A T hTD hcpt hsym hinj hAT
  classical
  have : ∀ μ : ℝ, FiniteDimensional ℝ (eigenspace (T : Module.End ℝ H) μ) :=
    fun μ => findim T hcpt hinj μ
  let E : ℝ → Submodule ℝ H := fun μ => eigenspace (T : Module.End ℝ H) μ
  let bb : ∀ μ : ℝ, OrthonormalBasis (Fin (Module.finrank ℝ (E μ))) ℝ (E μ) :=
    fun μ => stdOrthonormalBasis ℝ (E μ)
  let v : (Σ μ : ℝ, Fin (Module.finrank ℝ (E μ))) → H := fun a => (bb a.1 a.2 : H)
  have hfam : OrthogonalFamily ℝ (fun μ => E μ) (fun μ => (E μ).subtypeₗᵢ) :=
    hsym.orthogonalFamily_eigenspaces
  have hon : Orthonormal ℝ v :=
    hfam.orthonormal_sigma_orthonormal (fun μ => (bb μ).orthonormal)
  have hle : (⨆ μ, E μ) ≤ Submodule.span ℝ (Set.range v) := by
    refine iSup_le fun μ => ?_
    intro x hx
    have hy : (⟨x, hx⟩ : E μ) ∈ Submodule.span ℝ (Set.range (bb μ)) := by
      have h1 := (bb μ).toBasis.span_eq
      rw [OrthonormalBasis.coe_toBasis] at h1
      rw [h1]
      trivial
    have hmap := Submodule.mem_map_of_mem (f := (E μ).subtype) hy
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨⟨μ, i⟩, rfl⟩
  have hbot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    refine le_trans (Submodule.orthogonal_le hle) ?_
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hcpt hsym]
  let b : HilbertBasis (Σ μ : ℝ, Fin (Module.finrank ℝ (E μ))) ℝ H :=
    HilbertBasis.mkOfOrthogonalEqBot hon hbot
  have hb : ⇑b = v := HilbertBasis.coe_mkOfOrthogonalEqBot hon hbot
  refine ⟨_, b, fun a => a.1⁻¹, fun a => ?_⟩
  have hTv : T (v a) = a.1 • v a := by
    have := (bb a.1 a.2).2
    rw [mem_eigenspace_iff] at this
    exact this
  obtain ⟨hμ, hi, hA⟩ := eig_inv D A T hTD hinj hAT (v a) (hon.ne_zero a) a.1 hTv
  rw [hb]
  exact ⟨inv_ne_zero hμ, by rw [inv_inv]; exact hTv, hi, hA⟩
