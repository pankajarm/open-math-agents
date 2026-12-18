import OMAStatements.S_mo_450711
import Mathlib
-- Credit: @pankajarm

namespace OMA.X233w1B

open Module OMA.S_mo_450711

variable {U K H : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup K] [Module ℂ K] [AddCommGroup H] [Module ℂ H]

noncomputable def emb (B : K →ₗ[ℂ] U) : K →ₗ[ℂ] U × K :=
  (-B).prod LinearMap.id

theorem emb_inj (B : K →ₗ[ℂ] U) : Function.Injective (emb B) := by
  intro x y h
  have := congrArg Prod.snd h
  simpa [emb] using this

theorem ker_block_eq (B : K →ₗ[ℂ] U) (C : U →ₗ[ℂ] H) (D : K →ₗ[ℂ] H) :
    LinearMap.ker (block B C D) = Submodule.map (emb B) (LinearMap.ker (D - C.comp B)) := by
  ext ⟨u, k⟩
  simp only [LinearMap.mem_ker, Submodule.mem_map, block, emb]
  simp
  constructor
  · rintro ⟨h1, h2⟩
    have hu : u = -B k := eq_neg_of_add_eq_zero_left h1
    subst hu
    refine ⟨?_, rfl⟩
    rw [map_neg] at h2
    rw [← h2]; abel
  · rintro ⟨h1, rfl⟩
    refine ⟨by simp, ?_⟩
    rw [map_neg, ← h1]; abel

theorem finrank_ker_block [FiniteDimensional ℂ K] (B : K →ₗ[ℂ] U) (C : U →ₗ[ℂ] H)
    (D : K →ₗ[ℂ] H) :
    finrank ℂ (LinearMap.ker (block B C D)) = finrank ℂ (LinearMap.ker (D - C.comp B)) := by
  rw [ker_block_eq]
  exact (Submodule.equivMapOfInjective _ (emb_inj B) _).finrank_eq.symm

end OMA.X233w1B

open Module OMA.S_mo_450711 OMA.X233w1B in
theorem OMA.solution : type_of% @OMA.S_mo_450711.main := by
  intro U K H _ _ _ _ _ _ _ _ _ B C D g r₁ r₂ k d₁ d₂ hk hchi
  refine ⟨?_, ?_⟩
  · rw [finrank_ker_block, ← hk]
    constructor
    · intro h
      have hle := Submodule.finrank_le (LinearMap.ker (D - C.comp B))
      have : LinearMap.ker (D - C.comp B) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (le_antisymm hle h)
      rw [LinearMap.ker_eq_top, sub_eq_zero] at this
      exact this
    · intro h
      rw [h, sub_self, LinearMap.ker_zero, finrank_top]
  · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [← hchi, ← hk]
    push_cast
    ring
