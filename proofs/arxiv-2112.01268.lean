import OMAStatements.S_arxiv_2112_01268
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01268.main := by
  intro H V _ _ _ _ _ ρ ω halt hnd hinv
  intro U W
  have hrefl : ω.IsRefl := halt.isRefl
  set P : V → V := fun x => ((Fintype.card H : ℂ)⁻¹) • ∑ g, ρ g x with hP
  have hcard : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hPU : ∀ x, P x ∈ U := by
    intro x
    show P x ∈ ρ.invariants
    rw [Representation.mem_invariants]
    intro h
    simp only [hP, map_smul, map_sum]
    congr 1
    have : ∀ g, ρ h (ρ g x) = ρ (h * g) x := by
      intro g; rw [map_mul, Module.End.mul_apply]
    simp only [this]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g x)
  have hinvU : ∀ u ∈ U, ∀ g, ρ g u = u := fun u hu g =>
    (Representation.mem_invariants ρ u).mp hu g
  have hωP : ∀ u ∈ U, ∀ x, ω u (P x) = ω u x := by
    intro u hu x
    simp only [hP, map_smul, map_sum, smul_eq_mul]
    have : ∀ g, ω u (ρ g x) = ω u x := by
      intro g
      have := hinv g u x
      rw [hinvU u hu g] at this
      exact this
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hU : (ω.restrict U).Nondegenerate := by
    apply ω.nondegenerate_restrict_of_disjoint_orthogonal hrefl
    rw [Submodule.disjoint_def]
    intro x hx hxo
    apply hnd.1 x
    intro y
    rw [← hωP x hx y]
    exact hrefl _ _ (hxo (P y) (hPU y))
  have hC : IsCompl U W :=
    (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hrefl).mp hU
  have hWW : ω.orthogonal W = U := LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl U
  refine ⟨hU, ?_, hC, ?_, ?_⟩
  · apply ω.nondegenerate_restrict_of_disjoint_orthogonal hrefl
    rw [hWW]; exact hC.disjoint.symm
  · intro g x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    have := hinv g u x
    rw [hinvU u hu g] at this
    rw [this]; exact hx u hu
  · intro W' hC' hW'
    have hle : W' ≤ W := by
      intro x hx
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro u hu
      rw [← hωP u hu x]
      have h1 : P x ∈ W' := by
        simp only [hP]
        exact W'.smul_mem _ (W'.sum_mem fun g _ => hW' g x hx)
      have h2 : P x ∈ U ⊓ W' := ⟨hPU x, h1⟩
      rw [hC'.inf_eq_bot, Submodule.mem_bot] at h2
      rw [h2, map_zero]
    apply le_antisymm hle
    intro x hx
    have hx' : x ∈ U ⊔ W' := by rw [hC'.sup_eq_top]; trivial
    obtain ⟨u, hu, w', hw', rfl⟩ := Submodule.mem_sup.mp hx'
    have huW : u ∈ W := by
      have := W.sub_mem hx (hle hw')
      simpa using this
    have h2 : u ∈ U ⊓ W := ⟨hu, huW⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at h2
    rw [h2, zero_add]; exact hw'
