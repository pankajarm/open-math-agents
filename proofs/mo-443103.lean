import OMAStatements.S_mo_443103
import Mathlib
-- Credit: @pankajarm

namespace OMA.X213W2H

open scoped TensorProduct

open Classical in
theorem core (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {ι : Type*} (B : ι → L) (hB : LinearIndependent K B) :
    ∀ (n : ℕ) (s : Finset ι) (c : ι → L), (s.filter fun i => c i ≠ 0).card ≤ n →
      (∀ σ : L ≃ₐ[K] L, ∑ i ∈ s, c i * σ (B i) = 0) → ∀ i ∈ s, c i = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro s c hcard _ i hi
    have := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    rw [Finset.filter_eq_empty_iff] at this
    simpa using this hi
  | succ n ih =>
    intro s c hcard hP
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0, hc0⟩ := hne
    set c' : ι → L := fun i => (c i0)⁻¹ * c i with hc'
    have hP' : ∀ σ : L ≃ₐ[K] L, ∑ i ∈ s, c' i * σ (B i) = 0 := by
      intro σ
      have := hP σ
      simp only [hc', mul_assoc, ← Finset.mul_sum, this, mul_zero]
    have hc'0 : c' i0 = 1 := inv_mul_cancel₀ hc0
    have hfix : ∀ i ∈ s, ∀ τ : L ≃ₐ[K] L, τ (c' i) = c' i := by
      intro i hi τ
      have hd := ih s (fun i => τ (c' i) - c' i) ?_ ?_ i hi
      · exact sub_eq_zero.1 hd
      · -- support bound
        have hsub : (s.filter fun i => τ (c' i) - c' i ≠ 0) ⊆
            (s.filter fun i => c i ≠ 0).erase i0 := by
          intro j hj
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_erase, Finset.mem_filter]
          refine ⟨?_, hj.1, ?_⟩
          · rintro rfl
            apply hj.2
            rw [hc'0, map_one, sub_self]
          · intro hcj
            apply hj.2
            simp [hc', hcj]
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_of_mem (s := s.filter fun i => c i ≠ 0) (a := i0)
          (by simp [hi0, hc0])
        omega
      · intro σ
        have h0 := hP' (τ⁻¹ * σ)
        have h1 := congrArg τ h0
        rw [map_sum, map_zero] at h1
        simp only [sub_mul, Finset.sum_sub_distrib, hP' σ, sub_zero]
        rw [← h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        show τ (c' j) * σ (B j) = _
        rw [map_mul τ (c' j), AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    have hk : ∀ i ∈ s, ∃ k : K, algebraMap K L k = c' i := by
      intro i hi
      exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (c' i)).2 (hfix i hi)
    choose! k hk using hk
    have hsum : ∑ i ∈ s, k i • B i = 0 := by
      have := hP' 1
      rw [← this]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Algebra.smul_def, hk i hi, AlgEquiv.one_apply]
    have := linearIndependent_iff'.1 hB s k hsum i0 hi0
    have h2 := hk i0 hi0
    rw [this, map_zero, hc'0] at h2
    exact zero_ne_one h2

theorem solution' : type_of% @OMA.S_mo_443103.main := by
  intro K L _ _ _ _
  classical
  rw [injective_iff_map_eq_zero]
  intro z hz
  let B := Module.Basis.ofVectorSpace K L
  let bL := Algebra.TensorProduct.basis L B
  set c := bL.repr z with hc
  have hz' : z = ∑ i ∈ c.support, c i ⊗ₜ[K] B i := by
    conv_lhs => rw [← bL.linearCombination_repr z]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Algebra.TensorProduct.basis_repr_symm_apply' B (c i) i
  have hP : ∀ σ : L ≃ₐ[K] L, ∑ i ∈ c.support, c i * σ (B i) = 0 := by
    intro σ
    have := congrFun hz σ
    rw [hz', map_sum] at this
    simp only [OMA.S_mo_443103.galoisTensorMap, AlgHom.pi_apply, Finset.sum_apply, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  have hcore := core K L B B.linearIndependent _ c.support c le_rfl hP
  have hc0 : c = 0 := by
    ext i
    by_cases hi : i ∈ c.support
    · exact hcore i hi
    · simpa using hi
  rw [hc] at hc0
  exact bL.repr.map_eq_zero_iff.1 hc0

end OMA.X213W2H

theorem OMA.solution : type_of% @OMA.S_mo_443103.main := OMA.X213W2H.solution'
