import OMAStatements.S_mo_375313
import Mathlib

open OMA.S_mo_375313 groupCohomology
open scoped NumberField

theorem OMA.solution : type_of% @OMA.S_mo_375313.main := by
  intro k K _ _ _ _ _ _
  classical
  have hsurj : Function.Surjective (invariantDelta k K) := by
    rintro ⟨f, hf, hfU⟩
    obtain ⟨x, hx⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
    have hdx : delta k K x = f := funext fun σ => hx σ
    have hxmem : x ∈ invariantGenerators k K := by
      show delta k K x ∈ unitCocycles k K
      rw [hdx]
      exact ⟨hf, hfU⟩
    exact ⟨⟨x, hxmem⟩, Subtype.ext hdx⟩
  have hbase : ∀ x : invariantGenerators k K,
      invariantDelta k K x = 1 ↔ x ∈ baseGenerators k K := by
    intro x
    constructor
    · intro h
      have hfix : ∀ σ : K ≃ₐ[k] K, σ ((x : Kˣ) : K) = ((x : Kˣ) : K) := by
        intro σ
        have h1 : (σ • (x : Kˣ)) / (x : Kˣ) = 1 := by
          have h0 := congrArg (fun z : unitCocycles k K => (z : (K ≃ₐ[k] K) → Kˣ) σ) h
          simp only [Subgroup.coe_one, Pi.one_apply] at h0
          exact h0
        have h2 : σ • (x : Kˣ) = (x : Kˣ) := by rwa [div_eq_one] at h1
        calc σ ((x : Kˣ) : K) = ((σ • (x : Kˣ) : Kˣ) : K) := by
              simp [AlgEquiv.smul_units_def]
          _ = ((x : Kˣ) : K) := by rw [h2]
      obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed ((x : Kˣ) : K)).mpr hfix
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [map_zero] at hy
        exact (x : Kˣ).ne_zero hy.symm
      show (x : Kˣ) ∈ (Units.map (algebraMap k K).toMonoidHom).range
      exact ⟨Units.mk0 y hy0, Units.ext (by simpa using hy)⟩
    · intro h
      have h' : (x : Kˣ) ∈ (Units.map (algebraMap k K).toMonoidHom).range := h
      obtain ⟨u, hu⟩ := h'
      refine Subtype.ext (funext fun σ => ?_)
      show (σ • (x : Kˣ)) / (x : Kˣ) = (1 : (K ≃ₐ[k] K) → Kˣ) σ
      rw [Pi.one_apply, div_eq_one]
      refine Units.ext ?_
      rw [← hu]
      simp [AlgEquiv.smul_units_def, AlgEquiv.commutes]
  have hψsurj : Function.Surjective
      ((QuotientGroup.mk' ((integralGenerators k K).map (invariantDelta k K))).comp
        (invariantDelta k K)) := by
    exact (QuotientGroup.mk'_surjective _).comp hsurj
  have hker : ((QuotientGroup.mk' ((integralGenerators k K).map (invariantDelta k K))).comp
      (invariantDelta k K)).ker = integralGenerators k K ⊔ baseGenerators k K := by
    apply le_antisymm
    · intro x hx
      have hx' : invariantDelta k K x ∈ (integralGenerators k K).map (invariantDelta k K) := by
        have := MonoidHom.mem_ker.mp hx
        rwa [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
      obtain ⟨y, hy, hxy⟩ := hx'
      have h1 : invariantDelta k K (y⁻¹ * x) = 1 := by
        rw [map_mul, map_inv, hxy, inv_mul_cancel]
      have hmem : y⁻¹ * x ∈ baseGenerators k K := (hbase _).mp h1
      have hx2 : x = y * (y⁻¹ * x) := by group
      rw [hx2]
      exact mul_mem (Subgroup.mem_sup_left hy) (Subgroup.mem_sup_right hmem)
    · refine sup_le ?_ ?_
      · intro y hy
        refine MonoidHom.mem_ker.mpr ?_
        rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact ⟨y, hy, rfl⟩
      · intro y hy
        refine MonoidHom.mem_ker.mpr ?_
        rw [MonoidHom.comp_apply, (hbase y).mpr hy]
        simp
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hψsurj)).symm⟩
