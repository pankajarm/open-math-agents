import OMAStatements.S_mo_390468
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_390468

theorem OMA.solution : type_of% @OMA.S_mo_390468.main := by
  intro G H _ _ Z₁ Z₂ hZ₁ hZ₂ θ N iG iH
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [Subgroup.center_prod, Subgroup.mem_prod]
    exact ⟨hZ₁ z.2, (Subgroup.center H).inv_mem (hZ₂ (θ z).2)⟩
  · rw [injective_iff_map_eq_one]
    intro g hg
    have hm : ((g, 1) : G × H) ∈ N := (QuotientGroup.eq_one_iff _).mp hg
    obtain ⟨z, hz⟩ := hm
    have h1 : g = z.1 := congrArg Prod.fst hz
    have h2 : (1 : H) = (θ z).1⁻¹ := congrArg Prod.snd hz
    have h3 : θ z = 1 := by
      apply Subtype.ext
      rw [OneMemClass.coe_one]
      exact (inv_eq_one.mp h2.symm)
    have h4 : z = 1 := by
      have := congrArg θ.symm h3
      simpa using this
    rw [h1, h4]; rfl
  · rw [injective_iff_map_eq_one]
    intro h hh
    have hm : ((1, h) : G × H) ∈ N := (QuotientGroup.eq_one_iff _).mp hh
    obtain ⟨z, hz⟩ := hm
    have h1 : (1 : G) = z.1 := congrArg Prod.fst hz
    have h2 : h = (θ z).1⁻¹ := congrArg Prod.snd hz
    have h4 : z = 1 := Subtype.ext h1.symm
    rw [h2, h4, map_one]; simp
  · intro g h
    simp only [iG, iH, MonoidHom.comp_apply, ← map_mul]
    congr 1
    ext <;> simp
