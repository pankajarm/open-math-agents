import OMAStatements.S_mo_259177
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_259177.main := by
  classical
  intro n z hn hz S hS
  have hzi : IsIntegral ℚ z := (hz.isIntegral hn).tower_top
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hzi
  let zK : K := IntermediateField.AdjoinSimple.gen ℚ z
  have hzK : K.val zK = z := rfl
  have hpK : IsPrimitiveRoot zK n :=
    IsPrimitiveRoot.of_map_of_injective (f := K.val) (by rw [hzK]; exact hz) K.val.injective
  let α : K := ∑ i ∈ S, zK ^ i.val
  have hα : K.val α = ∑ i ∈ S, z ^ i.val := by simp only [α, map_sum, map_pow, hzK]
  have hα0 : α ≠ 0 := by
    intro h; apply hS; rw [← hα, h, map_zero]
  have hfin : Module.finrank ℚ K = n.totient := by
    rw [IntermediateField.adjoin.finrank hzi, ← Polynomial.cyclotomic_eq_minpoly_rat hz hn,
      Polynomial.natDegree_cyclotomic]
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ) = n.totient := by rw [AlgHom.card, hfin]
  -- bound for each embedding
  have hbound : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ α‖ ≤ (S.card : ℝ) := by
    intro σ
    have hσ : IsPrimitiveRoot (σ zK) n := hpK.map_of_injective σ.injective
    have : σ α = ∑ i ∈ S, (σ zK) ^ i.val := by simp [α]
    rw [this]
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hσ.norm'_eq_one hn.ne']
  -- norm is a nonzero integer
  have hint : IsIntegral ℤ (Algebra.norm ℚ α) := by
    apply Algebra.isIntegral_norm
    refine IsIntegral.sum _ (fun i _ => IsIntegral.pow ?_ _)
    exact (hpK.isIntegral hn)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hN0 : Algebra.norm ℚ α ≠ 0 := Algebra.norm_ne_zero_iff.mpr hα0
  have hm0 : m ≠ 0 := by rintro rfl; apply hN0; rw [← hm]; simp
  have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ α
  let ι : K →ₐ[ℚ] ℂ := K.val
  have key : (1 : ℝ) ≤ ‖∏ σ : K →ₐ[ℚ] ℂ, σ α‖ := by
    rw [← hprod, ← hm]
    simp only [eq_intCast, map_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hm0
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ι), norm_mul, norm_prod] at key
  have hια : ι α = ∑ i ∈ S, z ^ i.val := hα
  rw [hια] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc ∏ σ ∈ Finset.univ.erase ι, ‖σ α‖ ≤ ∏ σ ∈ Finset.univ.erase ι, (S.card : ℝ) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => hbound σ)
    _ = (S.card : ℝ) ^ (n.totient - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          hcard]
