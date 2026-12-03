import OMAStatements.S_mo_346180
import Mathlib

open Set MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_346180.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro R _ I Q f hQ hP g
    subst hQ
    constructor
    · rintro ⟨n, hn⟩ J hJ hf
      have hJ' := Submodule.mem_finsetInf.mp hn J hJ
      rcases (Ideal.isPrimary_iff.mp (hP J hJ)).2 (mul_comm (f ^ n) g ▸ hJ') with h | h
      · exact h
      · exact absurd (Ideal.mem_radical_of_pow_mem h) hf
    · intro h
      let nJ : Ideal R → ℕ := fun J =>
        if hf : f ∈ J.radical then Classical.choose hf else 0
      refine ⟨Q.sup nJ, Submodule.mem_finsetInf.mpr fun J hJ => ?_⟩
      by_cases hf : f ∈ J.radical
      · have h1 : f ^ nJ J ∈ J := by
          simp only [nJ, dif_pos hf]
          exact Classical.choose_spec hf
        have hle : nJ J ≤ Q.sup nJ := Finset.le_sup (f := nJ) hJ
        rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
        exact J.mul_mem_right _ h1
      · exact J.mul_mem_left _ (h J hJ hf)
  · intro k σ _ _ _ I f
    ext x
    simp only [mem_zeroLocus_iff, mem_vanishingIdeal_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro hx g ⟨n, hn⟩
      apply hx
      rintro y ⟨hy, hfy⟩
      have := hy _ hn
      rw [map_mul, map_pow] at this
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (eq_zero_of_pow_eq_zero h) hfy
      · exact h
    · intro hx p hp
      have hfp : f * p ∈ vanishingIdeal k (zeroLocus k I) := by
        rw [mem_vanishingIdeal_iff]
        intro y hy
        rw [map_mul]
        by_cases hfy : aeval y f = 0
        · rw [hfy, zero_mul]
        · rw [hp y ⟨hy, hfy⟩, mul_zero]
      rw [vanishingIdeal_zeroLocus_eq_radical] at hfp
      obtain ⟨m, hm⟩ := hfp
      rw [mul_pow] at hm
      have := hx (p ^ m) ⟨m, hm⟩
      rw [map_pow] at this
      exact eq_zero_of_pow_eq_zero this
