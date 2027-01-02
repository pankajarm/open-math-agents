import OMAStatements.S_mo_239179_c2
import Mathlib

open OMA.S_mo_239179_c2 PowerSeries

namespace W239179

lemma sub_trunc_dvd {R : Type} [CommRing R] (N : ℕ) (f : R⟦X⟧) :
    (X : R⟦X⟧) ^ N ∣ f - (trunc N f : R⟦X⟧) := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, Polynomial.coeff_coe, coeff_trunc, if_pos hm, sub_self]

end W239179

open W239179 in
theorem OMA.solution : type_of% @OMA.S_mo_239179_c2.main := by
  intro R _ I N hN
  set φ := (Ideal.Quotient.mk I).comp (Polynomial.coeToPowerSeries.ringHom (R := R)) with hφ
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨trunc N f, ?_⟩
    simp only [hφ, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply]
    rw [Ideal.Quotient.eq]
    obtain ⟨g, hg⟩ := sub_trunc_dvd N f
    have : (trunc N f : R⟦X⟧) - f = -(X ^ N * g) := by rw [← hg]; ring
    rw [this]
    exact I.neg_mem (I.mul_mem_right g hN)
  have hker : RingHom.ker φ = I.comap (Polynomial.coeToPowerSeries.ringHom (R := R)) := by
    ext p
    simp [hφ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨hsurj, ?_, ?_, ?_⟩
  · simp only [Ideal.mem_comap, map_pow]
    simpa [Polynomial.coeToPowerSeries.ringHom_apply] using hN
  · rw [← hker]
    exact ⟨RingHom.quotientKerEquivOfSurjective hsurj⟩
  · rw [eq_top_iff]
    rintro y -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hy : Ideal.Quotient.mk I f = Ideal.Quotient.mk I (trunc N f : R⟦X⟧) := by
      rw [Ideal.Quotient.eq]
      obtain ⟨g, hg⟩ := sub_trunc_dvd N f
      rw [hg]
      exact I.mul_mem_right g hN
    have hsum : (trunc N f : R⟦X⟧) = ∑ i : Fin N, coeff (i : ℕ) f • (X : R⟦X⟧) ^ (i : ℕ) := by
      ext m
      rw [Polynomial.coeff_coe, coeff_trunc, map_sum]
      simp only [coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨m, h⟩]
        · simp
        · intro b _ hb
          rw [if_neg]
          intro hm
          apply hb
          ext
          exact hm.symm
        · simp
      · rw [Finset.sum_eq_zero]
        intro b _
        rw [if_neg]
        intro hm
        apply h
        rw [hm]
        exact b.2
    rw [hy, hsum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← Ideal.Quotient.mkₐ_eq_mk R, map_smul, Ideal.Quotient.mkₐ_eq_mk]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
