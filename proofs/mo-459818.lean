import OMAStatements.S_mo_459818
import Mathlib

theorem OMA.mo459818_lin {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : L v = ∑ s, v s • L (Pi.single s 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← map_smul]
  congr 1
  ext t
  by_cases h : t = s
  · subst h; simp
  · simp [h]

theorem OMA.mo459818_entry {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) (j : Fin n) :
    (Matrix.mulVec (L (Matrix.mulVec G a)) b) j =
      ∑ t, a t * ∑ k, b k * ∑ s, G s t * L (Pi.single s 1) j k := by
  rw [OMA.mo459818_lin L (Matrix.mulVec G a)]
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem OMA.mo459818_key {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) :
    (∀ i j k : Fin n,
      (∑ s, (G s i * (L (Pi.single s 1)) j k - G s k * (L (Pi.single s 1)) j i)) = 0) ↔
      (∀ a b : Fin n → ℝ, Matrix.mulVec (L (Matrix.mulVec G a)) b =
        Matrix.mulVec (L (Matrix.mulVec G b)) a) := by
  constructor
  · intro h a b
    funext j
    rw [OMA.mo459818_entry, OMA.mo459818_entry]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    have := h t j k
    rw [Finset.sum_sub_distrib, sub_eq_zero] at this
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, this]
    ring
  · intro h i j k
    have := congrFun (h (Pi.single i 1) (Pi.single k 1)) j
    rw [OMA.mo459818_entry, OMA.mo459818_entry] at this
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at this
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact this

theorem OMA.solution : type_of% @OMA.S_mo_459818.main := by
  intro n g _ _ x
  exact OMA.mo459818_key (fderiv ℝ g x) (g x)
