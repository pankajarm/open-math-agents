import OMAStatements.S_mo_377008
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

lemma W8_int_sum2 {N : ℕ} (c : Fin N → Fin N → ℝ) (f : Fin N → Fin N → ℝ → ℝ)
    (hf : ∀ i k, Continuous (f i k)) (a b : ℝ) :
    ∫ x in a..b, ∑ i, ∑ k, c i k * f i k x = ∑ i, ∑ k, c i k * ∫ x in a..b, f i k x := by
  have hc1 : ∀ i, Continuous (fun x => ∑ k, c i k * f i k x) :=
    fun i => continuous_finsetSum _ (fun k _ => continuous_const.mul (hf i k))
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hc1 i).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hc2 : ∀ k, Continuous (fun x => c i k * f i k x) :=
    fun k => continuous_const.mul (hf i k)
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hc2 k).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact intervalIntegral.integral_const_mul _ _

theorem OMA.solution : type_of% @OMA.S_mo_377008.main := by
  refine ⟨?_, ?_⟩
  · dsimp only
    refine ⟨?_, ?_⟩
    · simp [Fin.sum_univ_two]
      norm_num
    · intro ξ
      simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply]
      nlinarith [sq_nonneg (9 * ξ 0 + 20 * ξ 1), sq_nonneg (ξ 1), sq_nonneg (ξ 0)]
  · intro N A P c a b u hc hab hP hpos hd hdd hcont ha hb
    have hibp : ∀ i k, ∫ x in a..b, u i x * deriv (deriv (u k)) x =
        -∫ x in a..b, deriv (u i) x * deriv (u k) x := by
      intro i k
      have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
        (u := u i) (u' := deriv (u i)) (v := deriv (u k)) (v' := deriv (deriv (u k)))
        (fun x _ => (hd i x).hasDerivAt) (fun x _ => (hdd k x).hasDerivAt)
        ((hdd i).continuous.intervalIntegrable _ _) ((hcont k).intervalIntegrable _ _)
      rw [this, ha i, hb i]; ring
    have hQ : P * A + A.transpose * P = P * A + (P * A).transpose := by
      rw [Matrix.transpose_mul, hP]
    have hpt1 : ∀ x, ∑ i : Fin N, ∑ j : Fin N,
        P i j * u i x * (∑ k : Fin N, A j k * deriv (deriv (u k)) x)
        = ∑ i : Fin N, ∑ k : Fin N, (P * A) i k * (u i x * deriv (deriv (u k)) x) := by
      intro x
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by ring))
    have hpt2 : ∀ x, ∑ i : Fin N, ∑ j : Fin N,
        (P * A + A.transpose * P) i j * deriv (u i) x * deriv (u j) x
        = 2 * ∑ i : Fin N, ∑ j : Fin N, (P * A) i j * (deriv (u i) x * deriv (u j) x) := by
      intro x
      have hsw : ∑ i : Fin N, ∑ j : Fin N, (P * A) j i * deriv (u i) x * deriv (u j) x =
          ∑ i : Fin N, ∑ j : Fin N, (P * A) i j * (deriv (u i) x * deriv (u j) x) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      rw [hQ]
      simp only [Matrix.add_apply, Matrix.transpose_apply, add_mul, Finset.sum_add_distrib]
      rw [hsw, two_mul]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    have h1 : 2 * (∫ x in a..b, ∑ i : Fin N, ∑ j : Fin N,
          P i j * u i x * (∑ k : Fin N, A j k * deriv (deriv (u k)) x)) =
        -(∫ x in a..b, ∑ i : Fin N, ∑ j : Fin N,
          (P * A + A.transpose * P) i j * deriv (u i) x * deriv (u j) x) := by
      rw [intervalIntegral.integral_congr (fun x _ => hpt1 x),
        intervalIntegral.integral_congr (fun x _ => hpt2 x)]
      rw [intervalIntegral.integral_const_mul]
      have e1 : ∫ x in a..b, ∑ i, ∑ k, (P * A) i k * (u i x * deriv (deriv (u k)) x) =
          ∑ i, ∑ k, (P * A) i k * ∫ x in a..b, u i x * deriv (deriv (u k)) x :=
        W8_int_sum2 (P * A) (fun i k x => u i x * deriv (deriv (u k)) x)
          (fun i k => (hd i).continuous.mul (hcont k)) a b
      have e2 : ∫ x in a..b, ∑ i, ∑ j, (P * A) i j * (deriv (u i) x * deriv (u j) x) =
          ∑ i, ∑ j, (P * A) i j * ∫ x in a..b, deriv (u i) x * deriv (u j) x :=
        W8_int_sum2 (P * A) (fun i k x => deriv (u i) x * deriv (u k) x)
          (fun i k => (hdd i).continuous.mul (hdd k).continuous) a b
      rw [e1, e2]
      simp only [hibp, mul_neg, Finset.sum_neg_distrib]
    refine ⟨h1, ?_⟩
    have hFc : Continuous (fun x => ∑ i : Fin N, ∑ j : Fin N,
        (P * A + A.transpose * P) i j * deriv (u i) x * deriv (u j) x) :=
      continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
        (continuous_const.mul (hdd i).continuous).mul (hdd j).continuous))
    have hGc : Continuous (fun x => c * ∑ i : Fin N, (deriv (u i) x) ^ 2) :=
      continuous_const.mul (continuous_finsetSum _ (fun i _ => (hdd i).continuous.pow 2))
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab (hGc.intervalIntegrable a b)
      (hFc.intervalIntegrable a b) (fun x _ => hpos (fun i => deriv (u i) x))
    rw [intervalIntegral.integral_const_mul] at hmono
    rw [h1]
    linarith
