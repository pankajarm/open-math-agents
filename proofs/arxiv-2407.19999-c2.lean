import OMAStatements.S_arxiv_2407_19999_c2
import Mathlib

namespace ARAnn
open OMA.S_arxiv_2407_19999_c2 CategoryTheory CategoryTheory.Abelian

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma stable_sub : stableAnn R M ⊆ arAnn R M := by
  rintro r ⟨n, a, b, hab⟩ i hi e
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hf : ModuleCat.ofHom a ≫ ModuleCat.ofHom b = r • 𝟙 (ModuleCat.of R M) := by
    ext x
    exact hab x
  haveI : Projective (ModuleCat.of R (Fin n → R)) := by
    rw [← IsProjective.iff_projective]
    infer_instance
  have h0 : (Ext.mk₀ (ModuleCat.ofHom b)).comp e (zero_add (j + 1)) = 0 := Ext.eq_zero_of_projective _
  calc r • e = (r • Ext.mk₀ (𝟙 (ModuleCat.of R M))).comp e (zero_add (j + 1)) := by simp
    _ = (Ext.mk₀ (ModuleCat.ofHom a ≫ ModuleCat.ofHom b)).comp e (zero_add (j + 1)) := by
        rw [hf, Ext.mk₀_smul]
    _ = (Ext.mk₀ (ModuleCat.ofHom a)).comp
          ((Ext.mk₀ (ModuleCat.ofHom b)).comp e (zero_add (j + 1))) (zero_add (j + 1)) := by
        rw [Ext.mk₀_comp_mk₀_assoc]
    _ = 0 := by rw [h0, Ext.comp_zero]

lemma ar_sub (h : SyzygyInAdd R M) : arAnn R M ⊆ stableAnn R M := by
  obtain ⟨n, m, g, s, p, hg, hsp⟩ := h
  intro r hr
  have hS := LinearMap.shortExact_shortComplexKer hg
  have key : ∀ e : Ext (ModuleCat.of R M) (ModuleCat.of R (LinearMap.ker g)) 1, r • e = 0 := by
    intro e
    let ι : Fin m → (ModuleCat.of R (LinearMap.ker g) ⟶ ModuleCat.of R (M × R)) :=
      fun j => ModuleCat.ofHom ((LinearMap.proj j).comp s)
    let π : Fin m → (ModuleCat.of R (M × R) ⟶ ModuleCat.of R (LinearMap.ker g)) :=
      fun j => ModuleCat.ofHom (p.comp (LinearMap.single R (fun _ => M × R) j))
    have hid : ∑ j, ι j ≫ π j = 𝟙 (ModuleCat.of R (LinearMap.ker g)) := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      have : p (∑ j, Pi.single j (s x j)) = x := by
        rw [Finset.univ_sum_single, hsp]
      rw [map_sum] at this
      simpa [ι, π, ModuleCat.hom_sum, LinearMap.sum_apply] using this
    have h1 : e = ∑ j, (e.comp (Ext.mk₀ (ι j)) (add_zero 1)).comp (Ext.mk₀ (π j)) (add_zero 1) := by
      have h2 : e = e.comp (Ext.mk₀ (𝟙 _)) (add_zero 1) := by simp
      rw [← hid, Ext.mk₀_sum, Ext.comp_sum] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← h2, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]
    rw [h1, Finset.smul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Ext.smul_comp, hr 1 one_pos, Ext.zero_comp]
  have h2 : (r • Ext.mk₀ (𝟙 (ModuleCat.of R M))).comp hS.extClass (zero_add 1) = 0 := by
    rw [Ext.smul_comp]
    have := key hS.extClass
    simpa using this
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ _ hS _ (zero_add 1) h2
  obtain ⟨φ, rfl⟩ := Ext.homEquiv₀.symm.surjective x
  have h3 : Ext.mk₀ (φ ≫ ModuleCat.ofHom g) = Ext.mk₀ (r • 𝟙 (ModuleCat.of R M)) := by
    rw [Ext.mk₀_smul, ← hx, ← Ext.mk₀_comp_mk₀]
    rfl
  have h4 := Ext.homEquiv₀.symm.injective h3
  exact ⟨n, φ.hom, g, fun y => congrArg (fun f => f.hom y) h4⟩

lemma proj_of_stable (h : (1 : R) ∈ stableAnn R M) : Module.Projective R M := by
  obtain ⟨n, a, b, hab⟩ := h
  exact Module.Projective.of_split a b (LinearMap.ext fun x => by simpa using hab x)

/-- A finitely generated projective syzygy is a direct summand of a power of `M ⊕ R`. -/
lemma syz_of_proj {n : ℕ} (g : (Fin n → R) →ₗ[R] M) (hg : Function.Surjective g)
    [Module.Finite R (LinearMap.ker g)] [Module.Projective R (LinearMap.ker g)] : SyzygyInAdd R M := by
  obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' R (LinearMap.ker g)
  obtain ⟨t, ht⟩ := Module.projective_lifting_property q LinearMap.id hq
  refine ⟨n, m, g, (LinearMap.inr R M R).compLeft (Fin m) ∘ₗ t,
    q ∘ₗ (LinearMap.snd R M R).compLeft (Fin m), hg, fun x => ?_⟩
  exact LinearMap.congr_fun ht x

end ARAnn

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R M _ _ _ h
    have he := Set.Subset.antisymm ARAnn.stable_sub (ARAnn.ar_sub h)
    exact ⟨he, fun hu => ARAnn.proj_of_stable (by rw [he, hu]; trivial)⟩
  · intro R M _ _ _ _ _ hpd
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
    have hS := LinearMap.shortExact_shortComplexKer hg
    haveI : Projective (ModuleCat.of R (Fin n → R)) := by
      rw [← IsProjective.iff_projective]
      infer_instance
    have h1 := hS.hasProjectiveDimensionLT_X₁ 1
      (inferInstanceAs (HasProjectiveDimensionLT (ModuleCat.of R (Fin n → R)) 1)) hpd
    have h2 : Projective (ModuleCat.of R (LinearMap.ker g)) :=
      projective_iff_hasProjectiveDimensionLT_one.2 h1
    haveI : Module.Projective R (LinearMap.ker g) := (IsProjective.iff_projective _).2 h2
    exact Set.Subset.antisymm ARAnn.stable_sub (ARAnn.ar_sub (ARAnn.syz_of_proj g hg))
  · intro R M _ _ _ _ _
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
    haveI : Module.FinitePresentation R (LinearMap.ker g) := Module.finitePresentation_of_finite R _
    haveI : Module.Flat R (LinearMap.ker g) := inferInstance
    haveI : Module.Projective R (LinearMap.ker g) := Module.Flat.projective_of_finitePresentation
    exact Set.Subset.antisymm ARAnn.stable_sub (ARAnn.ar_sub (ARAnn.syz_of_proj g hg))
