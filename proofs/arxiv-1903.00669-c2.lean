import OMAStatements.S_arxiv_1903_00669_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1903_00669_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_00669_c2.main := by
  intro n m hm _ L hdiv hlt J D U f c hJ hsum hD hU hf hc S T R
  have hprod (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : L (x*y) = L x + L y := by
    have h := hdiv (x*y) y (mul_pos hx hy) hy
    rw [mul_div_cancel_right₀ _ hy.ne'] at h
    linarith
  have hle {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : L x ≤ L y := by
    rcases h.eq_or_lt with e | e
    · exact le_of_eq (congrArg L e)
    exact (hlt _ _ hx e).le
  have htwo : 1 < 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm' : 0 < 2 * (m : ℝ) := lt_trans zero_lt_one htwo
  have hone : L 1 = 0 := by simpa using hdiv 1 1 zero_lt_one zero_lt_one
  let x := fun i => D i * f i
  have hx (i) : 0 < x i := mul_pos (hD i) (hf i)
  have base : S = score L J x c := by
    have h (i) : J i * L (x i / c i) = J i * L (D i / c i) + J i * L (f i) := by
      rw [hdiv _ _ (hx i) (hc i), hdiv _ _ (hD i) (hc i)]
      dsimp [x]
      rw [hprod _ _ (hD i) (hf i)]
      ring
    change plug L J D c f = score L J x c
    unfold plug score
    simp_rw [h]
    rw [Finset.sum_add_distrib]
    ring
  have shift : R = S + L (2 * (m : ℝ)) := by
    have h (i) : J i * L (x i / (2 * (m : ℝ) * c i)) =
        J i * L (x i / c i) - J i * L (2 * (m : ℝ)) := by
      rw [hdiv _ _ (hx i) (mul_pos hm' (hc i)), hdiv _ _ (hx i) (hc i),
          hprod _ _ hm' (hc i)]
      ring
    rw [base]
    change score L J x _ = _
    unfold score
    simp_rw [h]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    ring
  refine ⟨base, shift, ?_, ?_⟩
  · have hp := hlt _ _ zero_lt_one htwo
    rw [shift]
    linarith
  intro ε he he' hw
  have scaled (a : ℝ) (ha : 0 < a) :
      score L J (fun i => a * U i) c = T - L a := by
    have h (i) : J i * L (a * U i / c i) = J i * L (U i / c i) + J i * L a := by
      rw [hdiv _ _ (mul_pos ha (hU i)) (hc i), hdiv _ _ (hU i) (hc i),
          hprod _ _ ha (hU i)]
      ring
    change _ = score L J U c - L a
    unfold score
    simp_rw [h]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
    ring
  have anti (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
      score L J b c ≤ score L J a c := by
    unfold score
    apply neg_le_neg
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (hle (div_pos (ha i) (hc i)) (div_le_div_of_nonneg_right (hab i) (hc i).le)) (hJ i)
  rw [base, ← scaled (1 + ε) (by linarith), ← scaled (1 - ε) (by linarith)]
  exact ⟨anti _ _ hx (fun i => (hw i).2),
    anti _ _ (fun i => mul_pos (by linarith) (hU i)) (fun i => (hw i).1)⟩
