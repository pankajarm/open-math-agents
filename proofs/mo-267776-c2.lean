import OMAStatements.S_mo_267776_c2
import Mathlib

namespace K267776
open OMA.S_mo_267776_c2

variable {G R : Type} [AddCommGroup G] [Fintype G] [CommRing R] [Algebra ℂ R]

lemma rho0 (ρ : G → R ≃ₐ[ℂ] R) (hρ : ∀ a b x, ρ a (ρ b x) = ρ (a + b) x) (x : R) : ρ 0 x = x := by
  have := hρ 0 0 x
  rw [add_zero] at this
  exact (ρ 0).injective this

lemma semi (ρ : G → R ≃ₐ[ℂ] R) (hρ : ∀ a b x, ρ a (ρ b x) = ρ (a + b) x) (ψ : AddChar G ℂ) (h : G) (p : R) :
    ρ h (proj ρ ψ p) = ψ h • proj ρ ψ p := by
  have key : ∑ g, ψ (-g) • ρ (h + g) p = ψ h • ∑ g, ψ (-g) • ρ g p := by
    rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.addLeft h) (fun g => ψ h • ψ (-g) • ρ g p)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_addLeft, smul_smul]
    congr 1
    rw [← AddChar.map_add_eq_mul]
    congr 1; abel
  have e : ∀ g, ρ h (ψ (-g) • ρ g p) = ψ (-g) • ρ (h + g) p := fun g => by rw [map_smul, hρ]
  unfold proj
  rw [map_smul, map_sum, Finset.sum_congr rfl fun g _ => e g, key, smul_comm]

lemma decomp (ρ : G → R ≃ₐ[ℂ] R) (hρ : ∀ a b x, ρ a (ρ b x) = ρ (a + b) x) (p : R) :
    ∑ ψ : AddChar G ℂ, proj ρ ψ p = p := by
  classical
  unfold proj
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have : ∀ g : G, (∑ ψ : AddChar G ℂ, ψ (-g)) = if g = 0 then (Fintype.card G : ℂ) else 0 := by
    intro g
    rw [AddChar.sum_apply_eq_ite]
    simp
  simp only [this, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, rho0 ρ hρ, smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]

lemma csmul_mem (I : Ideal R) (c : ℂ) {x : R} (hx : x ∈ I) : c • x ∈ I := by
  rw [Algebra.smul_def]; exact I.mul_mem_left _ hx

lemma stable (ρ : G → R ≃ₐ[ℂ] R) (F : Set R) (hF : ∀ g, ∀ f ∈ F, ρ g f ∈ F) (g : G) :
    ∀ p ∈ Ideal.span F, ρ g p ∈ Ideal.span F := by
  intro p hp
  refine Submodule.span_induction (fun x hx => Ideal.subset_span (hF g x hx)) (by simp)
    (fun x y _ _ hx hy => by rw [map_add]; exact Ideal.add_mem _ hx hy)
    (fun a x _ hx => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx) hp

lemma proj_mem (ρ : G → R ≃ₐ[ℂ] R) (F : Set R) (hF : ∀ g, ∀ f ∈ F, ρ g f ∈ F) (ψ : AddChar G ℂ)
    (p : R) (hp : p ∈ Ideal.span F) : proj ρ ψ p ∈ Ideal.span F := by
  unfold proj
  refine csmul_mem _ _ (Ideal.sum_mem _ fun g _ => csmul_mem _ _ (stable ρ F hF g p hp))

end K267776

open K267776 in
theorem OMA.solution : type_of% @OMA.S_mo_267776_c2.main := by
  intro G R _ _ _ _ ρ F hρ hF
  refine ⟨semi ρ hρ, decomp ρ hρ, ?_, fun p => ⟨fun hp ψ => proj_mem ρ F hF ψ p hp, fun h => ?_⟩⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      intro f hf
      rw [← decomp ρ hρ f]
      exact Ideal.sum_mem _ fun ψ _ => Ideal.subset_span ⟨ψ, f, hf, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨ψ, f, hf, rfl⟩
      exact proj_mem ρ F hF ψ f (Ideal.subset_span hf)
  · rw [← decomp ρ hρ p]
    exact Ideal.sum_mem _ fun ψ _ => h ψ
