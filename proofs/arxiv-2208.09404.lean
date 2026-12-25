import OMAStatements.S_arxiv_2208_09404
import Mathlib
namespace OMA_H_O
open OMA.S_arxiv_2208_09404 Matrix

lemma J_eq (n : ℕ) : stdJ n = fromBlocks 0 1 (-1) 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [stdJ, Matrix.one_apply]
  split_ifs <;> simp
lemma JJ (n : ℕ) : stdJ n * stdJ n = -1 := by
  rw [J_eq, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp

lemma inv1 {n : ℕ} {c : ℝ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hc : 0 < c)
    (h : IsConformalSymplectic c M) : (-c⁻¹) • (stdJ n * Mᵀ * stdJ n) * M = 1 := by
  unfold IsConformalSymplectic at h
  rw [smul_mul_assoc, show stdJ n * Mᵀ * stdJ n * M = stdJ n * (Mᵀ * stdJ n * M) by
    simp only [Matrix.mul_assoc], h, mul_smul_comm, JJ, smul_smul]
  have : -c⁻¹ * c = -1 := by field_simp
  rw [this]; simp

lemma dual {n : ℕ} {c : ℝ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hc : 0 < c)
    (h : IsConformalSymplectic c M) : M * stdJ n * Mᵀ = c • stdJ n := by
  have h1 := mul_eq_one_comm.1 (inv1 hc h)
  rw [mul_smul_comm] at h1
  have h2 := congrArg (fun X => (c • X) * stdJ n) h1
  simp only [smul_smul] at h2
  have e : c * -c⁻¹ = -1 := by field_simp
  rw [e, smul_mul_assoc, smul_mul_assoc, one_mul,
    show M * (stdJ n * Mᵀ * stdJ n) * stdJ n = M * stdJ n * Mᵀ * (stdJ n * stdJ n) by
      simp only [Matrix.mul_assoc], JJ] at h2
  simpa using h2

lemma row_bound {ι : Type*} [Fintype ι] (u : ι → ℝ) (b r R c : ℝ) (hc : 0 < c) (hr : 0 < r)
    (hu : c ≤ ∑ i, u i ^ 2)
    (h : ∀ x : ι → ℝ, ∑ i, x i ^ 2 ≤ r ^ 2 → (∑ i, u i * x i + b) ^ 2 ≤ R ^ 2) :
    c * r ^ 2 ≤ R ^ 2 := by
  set S := ∑ i, u i ^ 2 with hS
  have hp : 0 < S := by linarith
  have hs : 0 < √S := Real.sqrt_pos.2 hp
  have hq : √S ^ 2 = S := Real.sq_sqrt hp.le
  have k : ∀ t : ℝ, t ^ 2 * S ≤ r ^ 2 → (t * S + b) ^ 2 ≤ R ^ 2 := by
    intro t ht
    have := h (fun i => t * u i) (by simp only [mul_pow, ← Finset.mul_sum]; exact ht)
    have e : ∑ i, u i * (t * u i) = t * S := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rwa [e] at this
  have e1 : (r / √S) ^ 2 * S = r ^ 2 := by rw [div_pow, hq]; field_simp
  have e2 : r / √S * S = r * √S := by
    rw [div_mul_eq_mul_div, div_eq_iff hs.ne', mul_assoc, ← pow_two, hq]
  have a1 := k (r / √S) e1.le
  have a2 := k (-(r / √S)) (by rw [neg_sq]; exact e1.le)
  rw [neg_mul, e2] at a2
  rw [e2] at a1
  have e3 : (r * √S) ^ 2 = r ^ 2 * S := by rw [mul_pow, hq]
  nlinarith [sq_nonneg b, mul_le_mul_of_nonneg_left hu (sq_nonneg r)]

lemma squeeze {n : ℕ} (hn : 0 < n) {c r R : ℝ} (hc : 0 < c) (hr : 0 < r)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (b : Fin n ⊕ Fin n → ℝ)
    (h : IsConformalSymplectic c M) (hx : ∀ x, inBall r x → inCylinder hn R (M.mulVec x + b)) :
    c * r ^ 2 ≤ R ^ 2 := by
  have hd := congrFun (congrFun (dual hc h) (Sum.inl ⟨0, hn⟩)) (Sum.inr ⟨0, hn⟩)
  set u := M (Sum.inl ⟨0, hn⟩) with hu
  set v := M (Sum.inr ⟨0, hn⟩) with hv
  have hd2 : ∑ i, u i * (stdJ n *ᵥ v) i = c := by
    rw [Matrix.mul_assoc, Matrix.mul_apply] at hd
    simpa [stdJ, Matrix.mul_apply, Matrix.mulVec, dotProduct, hu, hv] using hd
  have hw : ∑ i, (stdJ n *ᵥ v) i ^ 2 = ∑ i, v i ^ 2 := by
    simp [stdJ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_comm]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (stdJ n *ᵥ v)
  rw [hd2, hw] at cs
  by_cases hh : c ≤ ∑ i, u i ^ 2
  · refine row_bound u (b (Sum.inl ⟨0, hn⟩)) r R c hc hr hh fun x h1 => ?_
    have h2 := hx x h1
    simp only [inCylinder, Pi.add_apply, Matrix.mulVec, dotProduct] at h2
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans h2
  · have hh2 : c ≤ ∑ i, v i ^ 2 := by
      by_contra h3
      push_neg at hh h3
      have p1 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith
    refine row_bound v (b (Sum.inr ⟨0, hn⟩)) r R c hc hr hh2 fun x h1 => ?_
    have h2 := hx x h1
    simp only [inCylinder, Pi.add_apply, Matrix.mulVec, dotProduct] at h2
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h2

lemma two_le {n : ℕ} (hn : 0 < n) (x : Fin n ⊕ Fin n → ℝ) :
    x (Sum.inl ⟨0, hn⟩) ^ 2 + x (Sum.inr ⟨0, hn⟩) ^ 2 ≤ euclidNormSq x := by
  unfold euclidNormSq
  rw [Fintype.sum_sum_type]
  exact add_le_add
    (Finset.single_le_sum (f := fun i => x (Sum.inl i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ _))
    (Finset.single_le_sum (f := fun i => x (Sum.inr i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ _))
end OMA_H_O
open OMA.S_arxiv_2208_09404 OMA_H_O Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_09404.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n c M hc h
    have h1 := inv1 hc h
    have h2 := mul_eq_one_comm.1 h1
    refine ⟨dual hc h, ?_, _, ?_, h1, h2⟩
    · have hJ : (stdJ n).det ≠ 0 := by
        intro h0
        have := congrArg Matrix.det (show stdJ n * (-stdJ n) = 1 by rw [mul_neg, JJ, neg_neg])
        rw [det_mul, h0] at this; simp at this
      have := congrArg Matrix.det h
      rw [det_mul, det_mul, det_transpose, det_smul] at this
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      apply mul_right_cancel₀ hJ
      rw [two_mul]; linarith
    · generalize (-c⁻¹) • (stdJ n * Mᵀ * stdJ n) = N at h1 h2
      unfold IsConformalSymplectic at *
      have e : Nᵀ * (Mᵀ * stdJ n * M) * N = (M * N)ᵀ * stdJ n * (M * N) := by
        simp only [transpose_mul, Matrix.mul_assoc]
      rw [h, h2, mul_smul_comm, smul_mul_assoc] at e
      simp only [transpose_one, one_mul, mul_one] at e
      have e' := congrArg (fun X => c⁻¹ • X) e
      simp only [smul_smul] at e'
      rw [inv_mul_cancel₀ hc.ne', one_smul] at e'
      exact e'
  · intro n c₁ c₂ M₁ M₂ h1 h2
    unfold IsConformalSymplectic at *
    have e : (M₁ * M₂)ᵀ * stdJ n * (M₁ * M₂) = M₂ᵀ * (M₁ᵀ * stdJ n * M₁) * M₂ := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [e, h1, mul_smul_comm, smul_mul_assoc, h2, smul_smul]
  · intro n hn c r R hc hr hR
    constructor
    · rintro ⟨M, b, h, hx⟩; exact squeeze hn hc hr M b h hx
    · intro h
      refine ⟨√c • 1, 0, ?_, ?_⟩
      · unfold IsConformalSymplectic
        simp [smul_smul, Real.mul_self_sqrt hc.le]
      · intro x hx
        have := two_le hn x
        unfold inBall at hx
        simp only [inCylinder, smul_mulVec, one_mulVec, add_zero, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hc.le]
        nlinarith
  · intro n hn r R hr hR
    have he : 0 < R / (r + R) := by positivity
    set ε := R / (r + R) with hε
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    let d : Fin n → ℝ := fun i => (if i = ⟨0, by omega⟩ then ε else 1) * (if i = ⟨1, by omega⟩ then ε⁻¹ else 1)
    have hd : ∏ i, d i = 1 := by
      simp only [d, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
      exact mul_inv_cancel₀ he.ne'
    have d0 : d ⟨0, by omega⟩ = ε := by simp [d]
    refine ⟨diagonal (Sum.elim d d), ?_, ?_⟩
    · rw [det_diagonal, Fintype.prod_sum_type]; simp [hd]
    · intro x hx
      have := two_le (by omega : 0 < n) x
      unfold inBall at hx
      simp only [inCylinder, mulVec_diagonal, Sum.elim_inl, Sum.elim_inr, d0, mul_pow]
      have h5 : ε * r ≤ R := by
        rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      have h6 : (ε * r) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
      nlinarith [sq_nonneg ε, mul_le_mul_of_nonneg_left (this.trans hx) (sq_nonneg ε)]
