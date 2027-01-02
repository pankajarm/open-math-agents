import OMAStatements.S_mo_287371_c2
import Mathlib

namespace ChernNewton287371

lemma unit_fact_iff (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (hr : 1 ≤ r) :
    IsUnit ((r - 1).factorial : ℤ_[ℓ]) ↔ r ≤ ℓ := by
  have hp : ℓ.Prime := Fact.out
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hp,
    Nat.Prime.dvd_factorial hp]
  omega

end ChernNewton287371

open ChernNewton287371 in
theorem OMA.solution : type_of% @OMA.S_mo_287371_c2.main := by
  refine ⟨?_, ?_⟩
  · intro R σ _ _ t r hr hvan
    have h := congrArg (MvPolynomial.aeval t) (MvPolynomial.psum_eq_mul_esymm_sub_sum σ R r hr)
    simp only [MvPolynomial.esymm, MvPolynomial.psum, map_sum, map_prod, map_pow, map_mul,
      map_sub, map_neg, map_one, map_natCast, map_sub, MvPolynomial.aeval_X] at h
    have hz : ∀ a ∈ (Finset.HasAntidiagonal.antidiagonal r).filter (fun a => a.1 ∈ Set.Ioo 0 r),
        (-1 : R) ^ a.1 * (∑ s ∈ Finset.powersetCard a.1 Finset.univ, ∏ i ∈ s, t i) *
          ∑ i, t i ^ a.2 = 0 := by
      intro a ha
      rw [Finset.mem_filter, Set.mem_Ioo] at ha
      rw [hvan a.1 (by omega) ha.2.2, mul_zero, zero_mul]
    rw [h, Finset.sum_eq_zero hz, sub_zero]
    have : (-1 : R) ^ (r + 1) = (-1) ^ (r - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      simp [pow_succ]
    rw [this]
  · intro ℓ _ r hr
    have hp : ℓ.Prime := Fact.out
    refine ⟨?_, ?_⟩
    · rw [← unit_fact_iff ℓ r hr]
      constructor
      · intro hb
        obtain ⟨x, hx⟩ := hb.2 1
        exact IsUnit.of_mul_eq_one _ hx
      · intro hu
        obtain ⟨u, hu⟩ := hu
        have : (fun x : ℤ_[ℓ] => ((r - 1).factorial : ℤ_[ℓ]) * x) = fun x => u • x := by
          funext x; rw [Units.smul_def, hu, smul_eq_mul]
        rw [this]
        exact MulAction.bijective u
    · intro A M _ _ _ ch c hc
      refine ⟨fun hle => ?_, fun hlt x => ?_⟩
      · have hu : IsUnit ((-1) ^ (r - 1) * ((r - 1).factorial : ℤ_[ℓ])) :=
          (IsUnit.pow _ isUnit_one.neg).mul ((unit_fact_iff ℓ r hr).2 hle)
        obtain ⟨u, hu⟩ := hu
        have hcomp : (c : A → M) = (fun m : M => u • m) ∘ ch := by
          funext x; simp only [Function.comp_apply, Units.smul_def, hu, hc]
        rw [hcomp]
        exact (MulAction.bijective u).of_comp_iff' _
      · have hd : ℓ ∣ (r - 1).factorial := (Nat.Prime.dvd_factorial hp).2 (by omega)
        obtain ⟨k, hk⟩ := hd
        refine ⟨((-1) ^ (r - 1) * (k : ℤ_[ℓ])) • ch x, ?_⟩
        rw [hc, smul_smul, hk]
        congr 1
        push_cast
        ring
