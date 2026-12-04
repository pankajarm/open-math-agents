import OMAStatements.S_mo_240379
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_240379.main := by
  intro R _ I J hIJ n
  let f : (J.map (Ideal.Quotient.mk I)) →ₗ[R] (R ⧸ I) :=
    ((J.map (Ideal.Quotient.mk I)).restrictScalars R).subtype
  let g : (R ⧸ I) →ₗ[R] (R ⧸ J) := Submodule.factor hIJ
  let S : ShortComplex (ModuleCat.{_} R) :=
    { X₁ := OMA.S_mo_240379.idealQuotient I J
      X₂ := ModuleCat.of R (R ⧸ I)
      X₃ := ModuleCat.of R (R ⧸ J)
      f := ModuleCat.ofHom f
      g := ModuleCat.ofHom g
      zero := by
        ext ⟨x, hx⟩
        obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
          Function.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
        exact (Ideal.Quotient.eq_zero_iff_mem).2 hr }
  have hS : S.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro y
      constructor
      · intro hy
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hr : r ∈ J := (Ideal.Quotient.eq_zero_iff_mem).1 hy
        exact ⟨⟨Ideal.Quotient.mk I r, Ideal.mem_map_of_mem _ hr⟩, rfl⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩
        obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
        exact (Ideal.Quotient.eq_zero_iff_mem).2 hr
    · intro a b h
      exact Subtype.ext h
    · intro y
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I r, rfl⟩
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · exact hS.hasProjectiveDimensionLT_X₁ (n + 1) h1 h2
  · exact hS.hasProjectiveDimensionLT_X₃ (n + 1) h2 h1
  · exact hS.hasProjectiveDimensionLT_X₂ (n + 1) h1 h2

