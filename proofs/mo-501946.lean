import OMAStatements.S_mo_501946
import Mathlib

namespace OMA.W206

open MeasureTheory

theorem integ {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem L {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {m : ℕ} (u v : Fin m → C(X, ℝ)) (p s : X → ℝ)
    (hp : Continuous p) (hs : Continuous s) :
    ∑ k, (∫ x, p x * u k x ∂μ) * (∫ x, v k x * s x ∂μ) =
      ∫ y, ∫ x, ∑ k, p y * u k y * (v k x * s x) ∂μ ∂μ := by
  calc ∑ k, (∫ x, p x * u k x ∂μ) * (∫ x, v k x * s x ∂μ)
      = ∑ k, ∫ y, p y * u k y * (∫ x, v k x * s x ∂μ) ∂μ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_mul_const]
    _ = ∫ y, ∑ k, p y * u k y * (∫ x, v k x * s x ∂μ) ∂μ := by
        rw [integral_finsetSum]
        intro k _
        exact (integ μ _ (by fun_prop)).mul_const _
    _ = ∫ y, ∑ k, ∫ x, p y * u k y * (v k x * s x) ∂μ ∂μ := by
        congr 1; funext y
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul]
    _ = ∫ y, ∫ x, ∑ k, p y * u k y * (v k x * s x) ∂μ ∂μ := by
        congr 1; funext y
        rw [integral_finsetSum]
        intro k _
        exact (integ μ _ (by fun_prop)).const_mul _

theorem L2 {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {m n : ℕ} (u v : Fin m → C(X, ℝ)) (u' v' : Fin n → C(X, ℝ))
    (h : ∀ x y, ∑ i, u i y * v i x = ∑ i, u' i y * v' i x) (p s : X → ℝ)
    (hp : Continuous p) (hs : Continuous s) :
    ∑ k, (∫ x, p x * u k x ∂μ) * (∫ x, v k x * s x ∂μ) =
      ∑ k, (∫ x, p x * u' k x ∂μ) * (∫ x, v' k x * s x ∂μ) := by
  rw [L μ u v p s hp hs, L μ u' v' p s hp hs]
  congr 1; funext y; congr 1; funext x
  have e1 : ∑ k, p y * u k y * (v k x * s x) = p y * s x * ∑ k, u k y * v k x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
  have e2 : ∑ k, p y * u' k y * (v' k x * s x) = p y * s x * ∑ k, u' k y * v' k x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
  rw [e1, e2, h x y]

theorem det_one_add_nil {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ)
    (hD : D * D = 0) : (1 + D).det = 1 := by
  have hn : IsNilpotent D := ⟨2, by rw [pow_two, hD]⟩
  have hu := Matrix.isUnit_charpolyRev_of_isNilpotent hn
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hu
  have h0 := Matrix.eval_charpolyRev (M := D)
  rw [← hc, Polynomial.eval_C] at h0
  subst h0
  have key : Polynomial.eval (-1) D.charpolyRev = (1 + D).det := by
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    rcases eq_or_ne i j with hij | hij <;> simp [hij]
  rw [← key, ← hc, Polynomial.eval_C]

end OMA.W206

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_501946.main := by
  intro X _ _ _ _ μ _ m n u v u' v' h
  classical
  set G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ∫ x, v i x * u j x ∂μ with hG
  set B : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => ∫ x, v i x * u' j x ∂μ with hB
  set C : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => ∫ x, v' i x * u j x ∂μ with hC
  set G' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∫ x, v' i x * u' j x ∂μ with hG'
  have r1 : G * G = B * C := by
    ext i j; simp only [hG, hB, hC, Matrix.mul_apply, Matrix.of_apply]
    exact OMA.W206.L2 μ u v u' v' h _ _ (v i).continuous (u j).continuous
  have r2 : G * B = B * G' := by
    ext i j; simp only [hG, hB, hG', Matrix.mul_apply, Matrix.of_apply]
    exact OMA.W206.L2 μ u v u' v' h _ _ (v i).continuous (u' j).continuous
  have r3 : C * G = G' * C := by
    ext i j; simp only [hG, hC, hG', Matrix.mul_apply, Matrix.of_apply]
    exact OMA.W206.L2 μ u v u' v' h _ _ (v' i).continuous (u j).continuous
  have r4 : C * B = G' * G' := by
    ext i j; simp only [hB, hC, hG', Matrix.mul_apply, Matrix.of_apply]
    exact OMA.W206.L2 μ u v u' v' h _ _ (v' i).continuous (u' j).continuous
  set D := Matrix.fromBlocks G B (-C) (-G') with hD
  set M2 := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 0 C G' with hM2
  have hDD : D * D = 0 := by
    rw [hD, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, r1, r2, r3, r4]
    simp
  have hM2D : M2 * D = 0 := by
    rw [hD, hM2, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_neg, r3, r4]
    simp
  have hsplit : (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) + Matrix.fromBlocks G B 0 0 =
      (1 + M2) * (1 + D) := by
    rw [mul_add, mul_one, add_mul, one_mul, hM2D, add_zero, hD, hM2, ← Matrix.fromBlocks_one]
    simp only [Matrix.fromBlocks_add]
    congr 1 <;> simp
  have e1 : (1 + Matrix.fromBlocks G B 0 0).det = (1 + G).det := by
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_add]; simp only [add_zero, zero_add]
    rw [Matrix.det_fromBlocks_zero₂₁]; simp
  have e2 : (1 + M2).det = (1 + G').det := by
    rw [hM2, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]; simp only [add_zero, zero_add]
    rw [Matrix.det_fromBlocks_zero₁₂]; simp
  unfold OMA.S_mo_501946.kernelDet
  rw [← hG, ← hG', ← e1, ← e2, hsplit, Matrix.det_mul, OMA.W206.det_one_add_nil D hDD, mul_one]
