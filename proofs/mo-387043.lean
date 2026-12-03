import OMAStatements.S_mo_387043
import Mathlib

namespace OMA.W237b

open Matrix
open scoped Matrix.Norms.L2Operator

theorem exp_herm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (s : ℝ) :
    NormedSpace.exp (s • A) = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      diagonal (fun i => Real.exp (s * hA.eigenvalues i)) *
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  set U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUdef
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hU
  have hunit : IsUnit U :=
    (Matrix.isUnit_iff_isUnit_det U).2 (Matrix.isUnit_det_of_left_inverse hU)
  have h1 : s • A = U * diagonal (fun i => s * hA.eigenvalues i) * U⁻¹ := by
    refine (congrArg (fun M => s • M) hs).trans ?_
    rw [← hUdef, hinv, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    simp [diagonal_apply]
  rw [h1, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv, Pi.exp_def]
  congr 2
  funext i
  simp [Real.exp_eq_exp_ℝ]

theorem norm_le_entries {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) :
    ‖N‖ ≤ ∑ j, ∑ k, |N j k| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _) fun x => ?_
  set y := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) N x
  have hy : ‖y‖ ≤ ∑ j, |y j| := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, EuclideanSpace.basisFun_repr,
      Real.norm_eq_abs]
  refine hy.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hyj : y j = ∑ k, N j k * x k := by
    simp [y, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  rw [hyj, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := PiLp.norm_apply_le x k
  rwa [Real.norm_eq_abs] at this

theorem entry_le_norm {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    |N j j| ≤ ‖N‖ := by
  have h := Matrix.l2_opNorm_mulVec N (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin n) ℝ).symm
    (N *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp)) j
  rw [Real.norm_eq_abs] at this
  have hjj : ((EuclideanSpace.equiv (Fin n) ℝ).symm
      (N *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp)).ofLp j = N j j := by
    show (N *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) j = N j j
    simp
  rw [hjj] at this
  exact this

end OMA.W237b

open Matrix NormedSpace OMA.W237b in
open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_387043.main := by
  intro n A B hA hB
  set U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUdef
  set V := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hVdef
  set a := hA.eigenvalues with hadef
  set b := hB.eigenvalues with hbdef
  set W := star U * V with hWdef
  have hVV : star V * V = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hWt : ∀ i j, (star V * U) j i = W i j := by
    intro i j
    have : star V * U = star W := by rw [hWdef, star_mul, star_star]
    rw [this, Matrix.star_apply, star_trivial]
  -- the middle matrix
  set N : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
    diagonal (fun k => Real.exp (t / 2 * b k)) * (star V * U) *
      diagonal (fun i => Real.exp (t * a i)) * W * diagonal (fun k => Real.exp (t / 2 * b k))
    with hNdef
  have hM : ∀ t : ℝ, exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B) =
      V * N t * star V := by
    intro t
    rw [exp_herm B hB, exp_herm A hA, ← hUdef, ← hVdef, ← hadef, ← hbdef]
    simp only [hNdef, hWdef, Matrix.mul_assoc]
  have hNM : ∀ t : ℝ, N t = star V * (exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)) * V := by
    intro t
    rw [hM t, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVV, Matrix.one_mul, Matrix.mul_assoc,
      hVV, Matrix.mul_one]
  have hNentry : ∀ t j k, N t j k = ∑ i, Real.exp (t / 2 * b j) * W i j * Real.exp (t * a i) *
      W i k * Real.exp (t / 2 * b k) := by
    intro t j k
    simp only [hNdef]
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hWt]
  constructor
  · rintro ⟨C, hC⟩ i j hij
    by_contra hpos
    push Not at hpos
    set K := ‖star V‖ * C * ‖V‖ with hK
    have hbound : ∀ t : ℝ, 0 ≤ t → Real.exp (t * (a i + b j)) * W i j ^ 2 ≤ K := by
      intro t ht
      have h1 : |N t j j| ≤ K := by
        refine (entry_le_norm _ j).trans ?_
        rw [hNM t]
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        rw [hK]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)
      have h2 : Real.exp (t * (a i + b j)) * W i j ^ 2 ≤ N t j j := by
        rw [hNentry]
        have hterm : ∀ l, 0 ≤ Real.exp (t / 2 * b j) * W l j * Real.exp (t * a l) * W l j *
            Real.exp (t / 2 * b j) := by
          intro l
          have : Real.exp (t / 2 * b j) * W l j * Real.exp (t * a l) * W l j *
            Real.exp (t / 2 * b j) = (Real.exp (t / 2 * b j)) ^ 2 * Real.exp (t * a l) *
              W l j ^ 2 := by ring
          rw [this]
          positivity
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun l _ => hterm l)
          (Finset.mem_univ i))
        have : Real.exp (t * (a i + b j)) = Real.exp (t / 2 * b j) * Real.exp (t * a i) *
            Real.exp (t / 2 * b j) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
        rw [this]
        ring
      exact h2.trans ((le_abs_self _).trans h1)
    have hw : 0 < W i j ^ 2 := by positivity
    set s := a i + b j
    set t := (|K| / W i j ^ 2 + 1) / s with ht
    have ht0 : 0 ≤ t := by positivity
    have hts : t * s = |K| / W i j ^ 2 + 1 := by
      rw [ht]; field_simp
    have he := Real.add_one_le_exp (t * s)
    have hb := hbound t ht0
    rw [hts] at he hb
    have : |K| / W i j ^ 2 < Real.exp (|K| / W i j ^ 2 + 1) := by linarith
    have h3 : |K| < Real.exp (|K| / W i j ^ 2 + 1) * W i j ^ 2 := by
      rwa [div_lt_iff₀ hw] at this
    linarith [le_abs_self K]
  · intro hcond
    set c : Fin n → Fin n → ℝ := fun j k => ∑ i, |W i j| * |W i k| with hc
    refine ⟨‖V‖ * (∑ j, ∑ k, c j k) * ‖star V‖, fun t ht => ?_⟩
    rw [hM t]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_le_entries _).trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_)
    rw [hNentry]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases hij : W i j = 0
    · simp [hij]
    by_cases hik : W i k = 0
    · simp [hik]
    have e1 := hcond i j hij
    have e2 := hcond i k hik
    have hexp : Real.exp (t / 2 * b j) * Real.exp (t * a i) * Real.exp (t / 2 * b k) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      nlinarith
    have : Real.exp (t / 2 * b j) * W i j * Real.exp (t * a i) * W i k * Real.exp (t / 2 * b k)
        = (Real.exp (t / 2 * b j) * Real.exp (t * a i) * Real.exp (t / 2 * b k)) *
          (W i j * W i k) := by ring
    rw [this, abs_mul, abs_mul (W i j)]
    have hpos : 0 ≤ Real.exp (t / 2 * b j) * Real.exp (t * a i) * Real.exp (t / 2 * b k) := by
      positivity
    rw [abs_of_nonneg hpos]
    calc _ ≤ 1 * (|W i j| * |W i k|) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = _ := one_mul _
