import OMAStatements.S_mo_441049
import Mathlib

namespace OMA.P_mo_441049
open MeasureTheory Matrix MvPolynomial OMA.S_mo_441049

abbrev S : Type := Σ n : ℕ, (Euclid n → Euclid n)

theorem part2 (n : ℕ) : fullAverageZero n := by
  unfold fullAverageZero
  intro O μ hμ hp x
  letI : MeasurableSpace (Matrix.orthogonalGroup (Fin n) ℝ) := borel _
  have : BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ) := ⟨rfl⟩
  have h := integral_mul_left_eq_self (μ := μ)
    (fun g : Matrix.orthogonalGroup (Fin n) ℝ => x ⬝ᵥ ((g : Mat n) *ᵥ x)) (-1)
  have e : ∀ g : Matrix.orthogonalGroup (Fin n) ℝ,
      x ⬝ᵥ (((-1 * g : Matrix.orthogonalGroup (Fin n) ℝ) : Mat n) *ᵥ x) =
        -(x ⬝ᵥ ((g : Mat n) *ᵥ x)) := by
    intro g
    rw [neg_one_mul]
    rw [show (((-g : Matrix.orthogonalGroup (Fin n) ℝ)) : Mat n) = -(g : Mat n) from rfl]
    rw [Matrix.neg_mulVec, dotProduct_neg]
  simp only [e, integral_neg] at h
  linarith

theorem quad_sub {n : ℕ} (A B : Mat n) : quad (A - B) = quad A - quad B := by
  unfold quad
  simp only [Matrix.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem quad_smul {n : ℕ} (c : ℝ) (A : Mat n) : quad (c • A) = C c * quad A := by
  unfold quad
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

noncomputable def L {n : ℕ} (v : Fin n → ℝ) : Poly n := ∑ i, C (v i) * X i

theorem quad_vmv {n : ℕ} (v : Fin n → ℝ) : quad (vecMulVec v v) = L v * L v := by
  unfold quad L
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [vecMulVec_apply, map_mul]
  ring

theorem L_single {n : ℕ} (i : Fin n) : L (Pi.single i 1) = (X i : Poly n) := by
  unfold L
  simp [Pi.single_apply]

theorem L_add {n : ℕ} (v w : Fin n → ℝ) : L (v + w) = L v + L w := by
  unfold L
  simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem quad_one_mem (n : ℕ) : quad (1 : Mat n) ∈ finiteIdeal n := by
  have := Ideal.subset_span (α := Poly n)
    (s := {p | ∃ s : Finset (Mat n), 1 ∈ s ∧
    (∀ A ∈ s, A * Aᵀ = 1) ∧ (∀ A ∈ s, ∀ B ∈ s, A * B ∈ s) ∧
    p = C (s.card : ℝ)⁻¹ * ∑ A ∈ s, quad A}) ⟨{1}, by simp, by simp, by simp, rfl⟩
  unfold finiteIdeal
  simpa using this

theorem quad_vmv_mem {n : ℕ} (v : Fin n → ℝ) : quad (vecMulVec v v) ∈ finiteIdeal n := by
  by_cases hv : v = 0
  · subst hv
    have : quad (vecMulVec (0 : Fin n → ℝ) 0) = 0 := by
      unfold quad
      simp
    rw [this]
    exact Ideal.zero_mem _
  set d : ℝ := v ⬝ᵥ v with hd
  have hd0 : d ≠ 0 := by
    intro h0
    exact hv (dotProduct_self_eq_zero.mp h0)
  set c : ℝ := 2 / d with hc
  set M : Mat n := 1 - c • vecMulVec v v with hM
  have hMt : Mᵀ = M := by
    rw [hM, transpose_sub, transpose_smul, transpose_vecMulVec, transpose_one]
  have hMM : M * M = 1 := by
    rw [hM, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm,
      vecMulVec_mul_vecMulVec, ← hd]
    have : (c * c) • vecMulVec v (d • v) = (2 * c) • vecMulVec v v := by
      rw [show vecMulVec v (d • v) = d • vecMulVec v v by
        ext i j; simp [vecMulVec_apply]; ring]
      rw [smul_smul]
      congr 1
      rw [hc]
      field_simp
    rw [this, two_mul, add_smul]
    abel
  have hM1 : (1 : Mat n) ≠ M := by
    intro h
    have h' : c • vecMulVec v v = 0 := by
      have : M + c • vecMulVec v v = 1 := by rw [hM]; abel
      rw [← h] at this
      simpa using this
    have := congrArg Matrix.trace h'
    simp only [trace_smul, trace_zero, smul_eq_mul] at this
    have htr : (vecMulVec v v).trace = d := by
      simp [Matrix.trace, vecMulVec_apply, hd, dotProduct]
    rw [htr] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · rw [hc] at h1
      simp [hd0] at h1
    · exact hd0 h1
  have hgen := Ideal.subset_span (α := Poly n)
    (s := {p | ∃ s : Finset (Mat n), 1 ∈ s ∧
    (∀ A ∈ s, A * Aᵀ = 1) ∧ (∀ A ∈ s, ∀ B ∈ s, A * B ∈ s) ∧
    p = C (s.card : ℝ)⁻¹ * ∑ A ∈ s, quad A})
    ⟨{1, M}, by simp, by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · simp
      · rw [hMt, hMM], by
      intro A hA B hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB ⊢
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp [hMM], rfl⟩
  rw [Finset.card_pair hM1, Finset.sum_pair hM1, hM, quad_sub, quad_smul] at hgen
  have hq1 := quad_one_mem n
  have key : quad (vecMulVec v v) = C d * (quad 1 - C ((2 : ℕ) : ℝ)⁻¹ *
      (quad 1 + (quad 1 - C c * quad (vecMulVec v v)))) := by
    have e1 : C ((2 : ℕ) : ℝ)⁻¹ * (2 : Poly n) = 1 := by
      rw [show (2 : Poly n) = C (2 : ℝ) from (map_ofNat C 2).symm, ← C_mul]
      norm_num
    have e2 : C d * C ((2 : ℕ) : ℝ)⁻¹ * C c = (1 : Poly n) := by
      rw [← C_mul, ← C_mul, hc]
      rw [show (1 : Poly n) = C 1 by simp]
      congr 1
      field_simp
      norm_num
    linear_combination (C d * quad 1) * e1 - quad (vecMulVec v v) * e2
  rw [key]
  exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hq1 hgen)

theorem part3 (n : ℕ) : finiteIdeal n = Ideal.span {p | ∃ i j : Fin n, p = X i * X j} := by
  apply le_antisymm
  · unfold finiteIdeal
    rw [Ideal.span_le]
    rintro p ⟨s, -, -, -, rfl⟩
    apply Ideal.mul_mem_left
    apply Ideal.sum_mem
    intro A _
    unfold quad
    apply Ideal.sum_mem
    intro i _
    apply Ideal.sum_mem
    intro j _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, j, rfl⟩)
  · rw [Ideal.span_le]
    rintro p ⟨i, j, rfl⟩
    have hi := quad_vmv_mem (Pi.single i (1 : ℝ))
    have hj := quad_vmv_mem (Pi.single j (1 : ℝ))
    have hij := quad_vmv_mem (Pi.single i (1 : ℝ) + Pi.single j 1)
    rw [quad_vmv, L_single] at hi hj
    rw [quad_vmv, L_add, L_single, L_single] at hij
    have : (X i * X j : Poly n) = C (1 / 2 : ℝ) * ((X i + X j) * (X i + X j) - X i * X i
        - X j * X j) := by
      have e : C (1 / 2 : ℝ) * (2 : Poly n) = 1 := by
        rw [show (2 : Poly n) = C (2 : ℝ) from (map_ofNat C 2).symm, ← C_mul]
        norm_num
      linear_combination (-(X i * X j : Poly n)) * e
    rw [SetLike.mem_coe, this]
    exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.sub_mem _ hij hi) hj)

end OMA.P_mo_441049

open OMA.P_mo_441049 in
theorem OMA.solution : type_of% @OMA.S_mo_441049.main := by
  refine ⟨?_, OMA.P_mo_441049.part2, OMA.P_mo_441049.part3⟩
  intro h
  have h1 := h (S → Circle)
  have hc : Circle.exp Real.pi ≠ 1 := by
    intro h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
    norm_num at this
  set c := Circle.exp Real.pi
  obtain ⟨n, ρ, hinj, -⟩ := h1
  classical
  apply Function.cantor_injective
    (fun T : Set S => (⟨n, ⇑(ρ (fun s => if s ∈ T then c else 1))⟩ : S))
  intro T T' hT
  have h2 := sigma_mk_injective hT
  have h3 := hinj (DFunLike.coe_injective h2)
  ext s
  have h4 := congrFun h3 s
  by_cases hs : s ∈ T <;> by_cases hs' : s ∈ T' <;> simp [hs, hs'] at h4 ⊢
  · exact hc h4
  · exact hc h4.symm

