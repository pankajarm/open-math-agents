import OMAStatements.S_mo_46346
import Mathlib
-- Credit: @pankajarm

theorem OMA.coordsq_46346 {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {n : Nat} (b : Module.Basis (Fin n) K A) (x : Fin n → K) (k : Fin n) :
    ∑ i, ∑ j, x i * x j * b.equivFun (b i * b j) k =
      b.equivFun (b.equivFun.symm x * b.equivFun.symm x) k := by
  rw [Module.Basis.equivFun_symm_apply, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_46346.main := by
  intro K A _ _ _ _ n b
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  simp_rw [OMA.coordsq_46346 b]
  constructor
  · intro h x hx
    have h0 : b.equivFun.symm x * b.equivFun.symm x = 0 := by
      apply b.equivFun.injective; ext k; simpa using hx k
    have h1 : b.equivFun.symm x = 0 := by
      have := IsReduced.eq_zero (b.equivFun.symm x) ⟨2, by rw [sq]; exact h0⟩
      exact this
    have h2 := congrArg b.equivFun h1
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h2
  · intro h
    have : IsReduced A := by
      rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
      intro a ha
      have := h (b.equivFun a) (fun k => by simp [← sq, ha])
      simpa using congrArg b.equivFun.symm this
    exact IsArtinianRing.isSemisimpleRing_of_isReduced A
