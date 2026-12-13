import OMAStatements.S_mo_238110
import Mathlib
-- Credit: @pankajarm

namespace OMA.X216w2_238110

theorem res (g : ℕ) (hg : 1 < g)
    (H0_TC H0_TM H0_NC H1_TC H1_TM H1_NC : Type*)
    [AddCommGroup H0_TC] [Module ℂ H0_TC]
    [AddCommGroup H0_TM] [Module ℂ H0_TM]
    [AddCommGroup H0_NC] [Module ℂ H0_NC]
    [AddCommGroup H1_TC] [Module ℂ H1_TC]
    [AddCommGroup H1_TM] [Module ℂ H1_TM]
    [AddCommGroup H1_NC] [Module ℂ H1_NC]
    (f0 : H0_TC →ₗ[ℂ] H0_TM)
    (f1 : H0_TM →ₗ[ℂ] H0_NC)
    (δ : H0_NC →ₗ[ℂ] H1_TC)
    (f2 : H1_TC →ₗ[ℂ] H1_TM)
    (f3 : H1_TM →ₗ[ℂ] H1_NC)
    (hTC : Subsingleton H0_TC)
    (hrk : Module.finrank ℂ H1_TC = 3 * g - 3)
    (e1 : LinearMap.ker f1 = LinearMap.range f0)
    (e2 : LinearMap.ker δ = LinearMap.range f1)
    (e3 : LinearMap.ker f2 = LinearMap.range δ)
    (e4 : LinearMap.ker f3 = LinearMap.range f2)
    (hs : Function.Surjective f3)
    (hb : Function.Bijective δ) :
    Subsingleton H0_TM ∧
    Module.finrank ℂ H0_TM = 0 ∧
    δ ≠ 0 ∧
    (¬ ∃ s : H0_NC →ₗ[ℂ] H0_TM, f1.comp s = LinearMap.id) ∧
    f2 = 0 ∧
    Function.Bijective f3 := by
  have hr0 : LinearMap.range f0 = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact Submodule.zero_mem _
  have hf1inj : Function.Injective f1 := by
    rw [← LinearMap.ker_eq_bot, e1, hr0]
  have hr1 : LinearMap.range f1 = ⊥ := by
    rw [← e2, LinearMap.ker_eq_bot]
    exact hb.1
  have hf1z : ∀ x, f1 x = 0 := by
    intro x
    have : f1 x ∈ LinearMap.range f1 := ⟨x, rfl⟩
    rw [hr1] at this
    simpa using this
  have hTM : Subsingleton H0_TM := by
    constructor
    intro a b
    apply hf1inj
    rw [hf1z, hf1z]
  have hpos : 0 < Module.finrank ℂ H1_TC := by omega
  have hnt : Nontrivial H1_TC := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨y, hy⟩ := exists_ne (0 : H1_TC)
  obtain ⟨x, rfl⟩ := hb.2 y
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy (map_zero δ)
  refine ⟨hTM, Module.finrank_zero_of_subsingleton, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hy
    rw [h, LinearMap.zero_apply]
  · rintro ⟨s, hs'⟩
    apply hx
    have := LinearMap.congr_fun hs' x
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [← this, hf1z]
  · have : LinearMap.ker f2 = ⊤ := by
      rw [e3, LinearMap.range_eq_top]
      exact hb.2
    exact LinearMap.ker_eq_top.mp this
  · have hf2 : f2 = 0 := by
      have : LinearMap.ker f2 = ⊤ := by
        rw [e3, LinearMap.range_eq_top]
        exact hb.2
      exact LinearMap.ker_eq_top.mp this
    refine ⟨?_, hs⟩
    rw [← LinearMap.ker_eq_bot, e4, hf2, LinearMap.range_zero]

end OMA.X216w2_238110

theorem OMA.solution : type_of% @OMA.S_mo_238110.main :=
  fun g hg H0_TC H0_TM H0_NC H1_TC H1_TM H1_NC _ _ _ _ _ _ _ _ _ _ _ _ f0 f1 δ f2 f3 =>
    OMA.X216w2_238110.res g hg H0_TC H0_TM H0_NC H1_TC H1_TM H1_NC f0 f1 δ f2 f3
