import OMAStatements.S_mo_363586_c2
import Mathlib

namespace P363586

open OMA.S_mo_363586_c2 MeasureTheory

section Decomposition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

lemma decomp {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsSymm) :
    ∃ (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ), A * A.transpose = J + c • 1 := by
  let c := ∑ i, ∑ j, |J i j|
  have hc : (J + c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · have h1 : (J + c • (1 : Matrix (Fin n) (Fin n) ℝ)).transpose = J + c • 1 := by
        rw [Matrix.transpose_add, hJ, Matrix.transpose_smul, Matrix.transpose_one]
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    · have h1 : star x ⬝ᵥ ((J + c • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec x)
          = ∑ i, ∑ j, J i j * (x i * x j) + c * ∑ k, x k ^ 2 := by
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec]
        congr 1
        · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        · simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, star_trivial]
          exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      have h2 : ∀ i j, -(|J i j| * ∑ k, x k ^ 2) ≤ J i j * (x i * x j) := by
        intro i j
        have a1 : x i ^ 2 ≤ ∑ k, x k ^ 2 :=
          Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have a2 : x j ^ 2 ≤ ∑ k, x k ^ 2 :=
          Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        have a3 : |x i * x j| ≤ ∑ k, x k ^ 2 := by
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
        have a4 : |J i j * (x i * x j)| ≤ |J i j| * ∑ k, x k ^ 2 := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
        exact (abs_le.1 a4).1
      have h3 : -(c * ∑ k, x k ^ 2) ≤ ∑ i, ∑ j, J i j * (x i * x j) := by
        simp only [c, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact h2 i j
      linarith
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hc.nonneg
  refine ⟨c, B.transpose, ?_⟩
  rw [hB, Matrix.transpose_transpose, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

end Decomposition

lemma gauss_integrable (b : ℝ) : Integrable fun x : ℝ => Real.exp (-(x ^ 2 / 2) + b * x) := by
  have h := ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right b).const_mul
    (Real.exp (b ^ 2 / 2))
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [← Real.exp_add]; congr 1; ring

lemma gauss (b : ℝ) : ∫ x : ℝ, Real.exp (-(x ^ 2 / 2) + b * x)
    = √(2 * Real.pi) * Real.exp (b ^ 2 / 2) := by
  have h : ∀ x : ℝ, Real.exp (-(x ^ 2 / 2) + b * x)
      = Real.exp (b ^ 2 / 2) * Real.exp (-(1 / 2) * (x - b) ^ 2) := by
    intro x; rw [← Real.exp_add]; congr 1; ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => Real.exp (-(1 / 2) * x ^ 2)) b,
    integral_gaussian, mul_comm]
  congr 2; ring

lemma gauss_pi_integrable {n : ℕ} (b : Fin n → ℝ) :
    Integrable fun ξ : Fin n → ℝ => ∏ i, Real.exp (-(ξ i ^ 2 / 2) + b i * ξ i) :=
  Integrable.fintype_prod (f := fun i x => Real.exp (-(x ^ 2 / 2) + b i * x))
    (fun i => gauss_integrable (b i))

lemma gauss_pi {n : ℕ} (b : Fin n → ℝ) :
    ∫ ξ : Fin n → ℝ, ∏ i, Real.exp (-(ξ i ^ 2 / 2) + b i * ξ i)
      = √(2 * Real.pi) ^ n * Real.exp (∑ i, b i ^ 2 / 2) := by
  rw [integral_fintype_prod_volume_eq_prod (fun i x => Real.exp (-(x ^ 2 / 2) + b i * x))]
  simp_rw [gauss]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_sum]

lemma prod_cosh {n : ℕ} (t : Fin n → ℝ) :
    ∏ i, (2 * Real.cosh (t i)) = ∑ σ : Fin n → ℤˣ, Real.exp (∑ i, ((σ i : ℤ) : ℝ) * t i) := by
  have h : ∀ i, 2 * Real.cosh (t i) = ∑ s : ℤˣ, Real.exp (((s : ℤ) : ℝ) * t i) := by
    intro i
    rw [UnitsInt.univ, Finset.sum_pair (by decide), Real.cosh_eq]
    simp; ring
  simp_rw [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun σ _ => (Real.exp_sum _ _).symm

/-- The weight as a finite sum of Gaussians. -/
lemma weight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h ξ : Fin n → ℝ) :
    Real.exp (-action A h ξ) = ∑ σ : Fin n → ℤˣ, Real.exp (∑ i, h i * ((σ i : ℤ) : ℝ)) *
      ∏ j, Real.exp (-(ξ j ^ 2 / 2) + (∑ i, ((σ i : ℤ) : ℝ) * A i j) * ξ j) := by
  have h1 : Real.exp (-action A h ξ)
      = Real.exp (-(1 / 2 * ∑ i, ξ i ^ 2)) * ∏ i, (2 * Real.cosh (A.mulVec ξ i + h i)) := by
    have : ∏ i, (2 * Real.cosh (A.mulVec ξ i + h i))
        = Real.exp (∑ i, Real.log (2 * Real.cosh (A.mulVec ξ i + h i))) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ =>
        (Real.exp_log (mul_pos two_pos (Real.cosh_pos _))).symm
    rw [this, ← Real.exp_add, action]; congr 1; ring
  rw [h1, prod_cosh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Finset.sum_add_distrib]
  have h2 : ∑ i, ((σ i : ℤ) : ℝ) * (A.mulVec ξ i + h i)
      = ∑ i, h i * ((σ i : ℤ) : ℝ) + ∑ j, (∑ i, ((σ i : ℤ) : ℝ) * A i j) * ξ j := by
    simp only [mul_add, Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h2, Finset.sum_neg_distrib, Finset.mul_sum]
  have h3 : ∑ i, 1 / 2 * ξ i ^ 2 = ∑ i, ξ i ^ 2 / 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h3]; ring

lemma square {n : ℕ} (J A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hA : A * A.transpose = J + c • 1)
    (σ : Fin n → ℤˣ) : ∑ j, (∑ i, ((σ i : ℤ) : ℝ) * A i j) ^ 2 / 2
      = 1 / 2 * ∑ i, ∑ j, J i j * ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ) + c * n / 2 := by
  have hJ : ∀ i k, J i k = ∑ j, A i j * A k j - if i = k then c else 0 := by
    intro i k
    have := congrFun (congrFun hA i) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    linarith
  have hs : ∀ i, ((σ i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) = 1 := by
    intro i
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  have h1 : ∑ i, ∑ k, J i k * ((σ i : ℤ) : ℝ) * ((σ k : ℤ) : ℝ)
      = ∑ j, (∑ i, ((σ i : ℤ) : ℝ) * A i j) ^ 2 - c * n := by
    simp_rw [hJ, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp_rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_congr rfl fun i _ => by rw [mul_assoc, hs, mul_one]]
      simp [mul_comm]
  rw [h1, ← Finset.sum_div]; ring

lemma hs_identity {n : ℕ} (J A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (h : Fin n → ℝ)
    (hA : A * A.transpose = J + c • 1) :
    Integrable (fun ξ : Fin n → ℝ => Real.exp (-action A h ξ)) ∧
      isingZ J h = Real.exp (-(c * n / 2)) * (√(2 * Real.pi) ^ n)⁻¹ *
        ∫ ξ : Fin n → ℝ, Real.exp (-action A h ξ) := by
  have hint : ∀ σ ∈ (Finset.univ : Finset (Fin n → ℤˣ)), Integrable fun ξ : Fin n → ℝ =>
      Real.exp (∑ i, h i * ((σ i : ℤ) : ℝ)) *
      ∏ j, Real.exp (-(ξ j ^ 2 / 2) + (∑ i, ((σ i : ℤ) : ℝ) * A i j) * ξ j) :=
    fun σ _ => (gauss_pi_integrable _).const_mul _
  simp_rw [weight]
  refine ⟨integrable_finset_sum _ hint, ?_⟩
  rw [integral_finset_sum _ hint, Finset.mul_sum, isingZ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul, gauss_pi, square J A c hA σ, Real.exp_add, Real.exp_add, Real.exp_neg]
  have h1 : √(2 * Real.pi) ^ n ≠ 0 := by positivity
  have h2 := (Real.exp_pos (c * n / 2)).ne'
  field_simp

lemma tanh_deriv (t : ℝ) : HasDerivAt (fun x => Real.sinh x / Real.cosh x)
    (1 - (Real.sinh t / Real.cosh t) ^ 2) t := by
  have hc := (Real.cosh_pos t).ne'
  have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc
  have e : 1 - (Real.sinh t / Real.cosh t) ^ 2
      = (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hc), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hc)]; ring
  rw [e]; exact h

lemma logcosh_deriv (t : ℝ) : HasDerivAt (fun x => Real.log (Real.cosh x))
    (Real.sinh t / Real.cosh t) t := (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'

lemma nonneg_of_deriv {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hf : ∀ x, 0 ≤ x → 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(h x).deriv]
      rw [interior_Ici] at hx
      exact hf x (le_of_lt hx))
  have := this (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  rwa [h0] at this

lemma tanh_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.sinh t / Real.cosh t :=
  div_nonneg (Real.sinh_nonneg_iff.2 ht) (Real.cosh_pos t).le

lemma tanh_le {t : ℝ} (ht : 0 ≤ t) : Real.sinh t / Real.cosh t ≤ t := by
  have := nonneg_of_deriv (f := fun x => x - Real.sinh x / Real.cosh x)
    (fun x => (hasDerivAt_id x).sub (tanh_deriv x)) (by simp) (fun x _ => by
      have := sq_nonneg (Real.sinh x / Real.cosh x)
      linarith) ht
  simpa using this

lemma tanh_ge {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 3 ≤ Real.sinh t / Real.cosh t := by
  have := nonneg_of_deriv (f := fun x => Real.sinh x / Real.cosh x - (x - x ^ 3 / 3))
    (fun x => (tanh_deriv x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)))
    (by simp) (fun x hx => by
      have := tanh_le hx
      have := tanh_nonneg hx
      push_cast; norm_num
      nlinarith) ht
  linarith

lemma tanh_le' {t : ℝ} (ht : 0 ≤ t) :
    Real.sinh t / Real.cosh t ≤ t - t ^ 3 / 3 + 2 * t ^ 5 / 15 := by
  have := nonneg_of_deriv (f := fun x => x - x ^ 3 / 3 + 2 * x ^ 5 / 15 - Real.sinh x / Real.cosh x)
    (fun x => (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
      (((hasDerivAt_pow 5 x).const_mul 2).div_const 15)).sub (tanh_deriv x))
    (by simp) (fun x hx => by
      have h1 := tanh_ge hx
      have h2 := tanh_nonneg hx
      have h3 : x ^ 2 - 2 * x ^ 4 / 3 ≤ (Real.sinh x / Real.cosh x) ^ 2 := by
        by_cases h : 0 ≤ x - x ^ 3 / 3
        · have h4 : (x - x ^ 3 / 3) ^ 2 ≤ (Real.sinh x / Real.cosh x) ^ 2 := by gcongr
          have h5 : (x - x ^ 3 / 3) ^ 2 = x ^ 2 - 2 * x ^ 4 / 3 + (x ^ 3 / 3) ^ 2 := by ring
          nlinarith [sq_nonneg (x ^ 3 / 3)]
        · have h6 : x * (1 - x ^ 2 / 3) < 0 := by nlinarith
          have h7 : 1 - x ^ 2 / 3 < 0 := by
            by_contra hn; exact absurd h6 (not_lt.2 (mul_nonneg hx (not_lt.1 hn)))
          have h8 : x ^ 2 * (1 - 2 * x ^ 2 / 3) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
          nlinarith [sq_nonneg (Real.sinh x / Real.cosh x)]
      push_cast; norm_num
      linarith) ht
  linarith

lemma quartic_nonneg {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 2 - t ^ 4 / 12 ≤ Real.log (Real.cosh t) ∧
      Real.log (Real.cosh t) ≤ t ^ 2 / 2 - t ^ 4 / 12 + t ^ 6 / 45 := by
  constructor
  · have := nonneg_of_deriv (f := fun x => Real.log (Real.cosh x) - (x ^ 2 / 2 - x ^ 4 / 12))
      (fun x => (logcosh_deriv x).sub
        (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 4 x).div_const 12)))
      (by simp) (fun x hx => by
        have := tanh_ge hx
        push_cast; norm_num
        linarith) ht
    linarith
  · have := nonneg_of_deriv
      (f := fun x => x ^ 2 / 2 - x ^ 4 / 12 + x ^ 6 / 45 - Real.log (Real.cosh x))
      (fun x => ((((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 4 x).div_const 12)).add
        ((hasDerivAt_pow 6 x).div_const 45)).sub (logcosh_deriv x))
      (by simp) (fun x hx => by
        have := tanh_le' hx
        push_cast; norm_num
        linarith) ht
    linarith

lemma quartic (t : ℝ) : t ^ 2 / 2 - t ^ 4 / 12 ≤ Real.log (Real.cosh t) ∧
      Real.log (Real.cosh t) ≤ t ^ 2 / 2 - t ^ 4 / 12 + t ^ 6 / 45 := by
  have h := quartic_nonneg (abs_nonneg t)
  have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
  have h4 : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, h2]
  have h6 : |t| ^ 6 = t ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, h2]
  rwa [Real.cosh_abs, h2, h4, h6] at h

end P363586

theorem OMA.solution : type_of% @OMA.S_mo_363586_c2.main :=
  ⟨fun _ J hJ => P363586.decomp J hJ, fun _ J A c h hA => P363586.hs_identity J A c h hA,
    P363586.quartic⟩
