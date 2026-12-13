import OMAStatements.S_mo_267776
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_267776

theorem OMA.span_inv_267776 {G R : Type*} [Group G] [Fintype G] [CommRing R] [Algebra ℂ R]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (F : Set R) (hF : ∀ (g : G), ∀ f ∈ F, ρ g f ∈ F)
    (g : G) (p : R) (hp : p ∈ Ideal.span F) : ρ g p ∈ Ideal.span F := by
  have h : Ideal.span F ≤ Ideal.comap (ρ g) (Ideal.span F) := by
    rw [Ideal.span_le]
    intro f hf
    rw [SetLike.mem_coe, Ideal.mem_comap]
    exact Ideal.subset_span (hF g f hf)
  have := h hp
  rwa [Ideal.mem_comap] at this

theorem OMA.reyn_inv_267776 {G R : Type*} [Group G] [Fintype G] [CommRing R] [Algebra ℂ R]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (p : R) (g : G) : ρ g (reynolds ρ p) = reynolds ρ p := by
  unfold reynolds
  rw [map_smul, map_sum]
  congr 1
  have : ∀ h : G, ρ g (ρ h p) = ρ (g * h) p := by
    intro h
    rw [map_mul, AlgEquiv.mul_apply]
  simp only [this]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => ρ h p)

theorem OMA.reyn_fix_267776 {G R : Type*} [Group G] [Fintype G] [CommRing R] [Algebra ℂ R]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (p : R) (hp : ∀ g : G, ρ g p = p) : reynolds ρ p = p := by
  unfold reynolds
  simp only [hp, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast Fintype.card_ne_zero

theorem OMA.solution : type_of% @OMA.S_mo_267776.main := by
  intro G R _ _ _ _ ρ F hF
  refine ⟨OMA.span_inv_267776 ρ F hF, OMA.reyn_inv_267776 ρ, OMA.reyn_fix_267776 ρ, ?_, ?_⟩
  · intro p
    exact OMA.reyn_fix_267776 ρ _ (OMA.reyn_inv_267776 ρ p)
  · intro p hp
    unfold reynolds
    rw [Algebra.smul_def]
    apply Ideal.mul_mem_left
    exact Ideal.sum_mem _ (fun g _ => OMA.span_inv_267776 ρ F hF g p hp)
