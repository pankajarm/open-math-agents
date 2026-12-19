import OMAStatements.S_mo_395553
import Mathlib
-- Credit: @pankajarm

open Polynomial

namespace OMA.X287w3B

theorem part1 (d : ℕ) (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (I J : Ideal A) (eI : (A ⧸ I) ≃ₗ[R] (Fin d → R)) (eJ : (A ⧸ J) ≃ₗ[R] (Fin d → R)) :
    (∀ x ∈ I, Ideal.Quotient.mk J x = 0) ↔ I = J := by
  constructor
  · intro h
    have hIJ : I ≤ J := fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (h x hx)
    let φ : (A ⧸ I) →ₗ[R] (A ⧸ J) := (Ideal.Quotient.factorₐ R hIJ).toLinearMap
    have hφs : Function.Surjective φ := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I x, rfl⟩
    let ψ : (Fin d → R) →ₗ[R] (Fin d → R) :=
      eJ.toLinearMap ∘ₗ φ ∘ₗ eI.symm.toLinearMap
    have hψs : Function.Surjective ψ :=
      eJ.surjective.comp (hφs.comp eI.symm.surjective)
    have hψi := OrzechProperty.injective_of_surjective_endomorphism ψ hψs
    have hφi : Function.Injective φ := by
      intro a b hab
      have : ψ (eI a) = ψ (eI b) := by
        simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply, hab]
      exact eI.injective (hψi this)
    refine le_antisymm hIJ ?_
    intro x hx
    have h1 : φ (Ideal.Quotient.mk I x) = φ 0 := by
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hφi h1)
  · rintro rfl x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem part2 (A : Type) [CommRing A] (g f : A) (hg : ∀ a b : A, g*a = g*b → a = b) :
    (∀ x y : A, g*f ∣ g*x-g*y ↔ f ∣ x-y) ∧
      (∀ z : A, g ∣ z ↔ ∃ x : A, g*f ∣ z-g*x) := by
  refine ⟨fun x y => ⟨?_, ?_⟩, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, hg _ _ ?_⟩
    rw [mul_sub, hc]; ring
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← mul_sub, hc]; ring
  · rintro ⟨w, rfl⟩
    exact ⟨w, by simp⟩
  · rintro ⟨x, c, hc⟩
    exact ⟨x + f * c, by linear_combination hc⟩

theorem part3 (d : ℕ) (B : Type) [CommRing B] (r : ℕ) (hr : r ≤ d) :
    (∀ roots : Fin d → B, OMA.S_mo_395553.pushClass r roots =
        ∑ t ∈ Finset.univ.powersetCard (d-r), ∏ i ∈ t, roots i) ∧
      (∀ (l : Fin d → B) (diag : Fin d → Fin d → B),
        OMA.S_mo_395553.pushClass r (OMA.S_mo_395553.graphRoot l diag) =
          ∑ t ∈ Finset.univ.powersetCard (d-r),
            ∏ i ∈ t, (l i - ∑ j ∈ Finset.Iio i, diag j i)) := by
  have key : ∀ roots : Fin d → B, OMA.S_mo_395553.pushClass r roots =
      ∑ t ∈ Finset.univ.powersetCard (d-r), ∏ i ∈ t, roots i := by
    intro roots
    unfold OMA.S_mo_395553.pushClass
    have h := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin d)) roots
      (k := r) (by simpa using hr)
    simpa using h
  exact ⟨key, fun l diag => key _⟩

end OMA.X287w3B

theorem OMA.solution : type_of% @OMA.S_mo_395553.main := by
  intro d
  exact ⟨fun R A _ _ _ I J eI eJ => OMA.X287w3B.part1 d R A I J eI eJ,
    fun A _ g f hg => OMA.X287w3B.part2 A g f hg,
    fun B _ r hr => OMA.X287w3B.part3 d B r hr⟩
