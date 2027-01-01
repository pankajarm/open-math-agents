import OMAStatements.S_mo_203543_c2
import Mathlib

namespace InvolPair

theorem small_inv (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (u v : V →ₗ[ℂ] V) (hu : u * u = 1) (hv : v * v = 1) :
    ∃ W : Submodule ℂ V, W ≠ ⊥ ∧ Module.finrank ℂ W ≤ 2 ∧
      (∀ x ∈ W, u x ∈ W) ∧ (∀ x ∈ W, v x ∈ W) := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (u * v)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have hx0 : x ≠ 0 := hx.2
  have hxe : u (v x) = c • x := hx.apply_eq_smul
  have huu : ∀ y, u (u y) = y := fun y => by
    have := congrArg (fun f : V →ₗ[ℂ] V => f y) hu; simpa using this
  have hvv : ∀ y, v (v y) = y := fun y => by
    have := congrArg (fun f : V →ₗ[ℂ] V => f y) hv; simpa using this
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hx0
    have : u (v x) = 0 := by simpa using hxe
    have h2 : v x = 0 := by rw [← huu (v x), this, map_zero]
    rw [← hvv x, h2, map_zero]
  -- v x = c • u x
  have hvx : v x = c • u x := by
    rw [← huu (v x), hxe, map_smul]
  -- v (u x) = c⁻¹ • x
  have hvux : v (u x) = c⁻¹ • x := by
    have h1 : c • v (u x) = x := by
      calc c • v (u x) = v (c • u x) := (map_smul v c (u x)).symm
        _ = v (v x) := by rw [hvx]
        _ = x := hvv x
    calc v (u x) = c⁻¹ • (c • v (u x)) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = c⁻¹ • x := by rw [h1]
  let b : Fin 2 → V := ![x, u x]
  let W := Submodule.span ℂ (Set.range b)
  have hx_mem : x ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have hux_mem : u x ∈ W := Submodule.subset_span ⟨1, rfl⟩
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hx0
    have : x ∈ (⊥ : Submodule ℂ V) := h ▸ hx_mem
    simpa using this
  · have := finrank_range_le_card (R := ℂ) b
    simpa [Set.finrank] using this
  · have hle : W ≤ W.comap u := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hux_mem
      · show u (u x) ∈ W
        rw [huu]; exact hx_mem
    exact fun y hy => hle hy
  · have hle : W ≤ W.comap v := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · show v x ∈ W
        rw [hvx]; exact W.smul_mem _ hux_mem
      · show v (u x) ∈ W
        rw [hvux]; exact W.smul_mem _ hx_mem
    exact fun y hy => hle hy

end InvolPair

theorem OMA.solution : type_of% @OMA.S_mo_203543_c2.main := by
  intro V _ _ _ _ u v hu hv
  obtain ⟨W, hW0, hW2, hWu, hWv⟩ := InvolPair.small_inv V u v hu hv
  refine ⟨⟨W, hW0, hW2, hWu, hWv⟩, fun hirr => ?_⟩
  rcases hirr W hWu hWv with h | h
  · exact absurd h hW0
  · subst h
    simpa [finrank_top] using hW2
