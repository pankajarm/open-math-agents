import OMAStatements.S_mo_501750_c2
import Mathlib

namespace W3fMo501750

open Finset Complex

variable {ι X : Type} [Fintype ι] [Fintype X]

/-- The spectral kernel of the family `a`. -/
noncomputable def K (a : ι → X → ℂ) (n m : X) : ℂ := ∑ f, a f n * (starRingEnd ℂ) (a f m)

theorem K_symm (a : ι → X → ℂ) (n m : X) : ‖K a m n‖ = ‖K a n m‖ := by
  have h : K a m n = (starRingEnd ℂ) (K a n m) := by
    unfold K
    rw [map_sum]
    exact Finset.sum_congr rfl fun f _ => by
      rw [map_mul, Complex.conj_conj, mul_comm]
  rw [h, RCLike.norm_conj]

theorem expand (a : ι → X → ℂ) (α : X → ℂ) :
    ((∑ f, ‖∑ n, α n * a f n‖ ^ 2 : ℝ) : ℂ)
      = ∑ n, ∑ m, α n * (starRingEnd ℂ) (α m) * K a n m := by
  have h1 : ∀ f : ι, ((‖∑ n, α n * a f n‖ ^ 2 : ℝ) : ℂ)
      = (∑ n, α n * a f n) * (starRingEnd ℂ) (∑ n, α n * a f n) := by
    intro f
    rw [Complex.mul_conj']
    push_cast
    ring
  have h2 : ∀ f : ι, (∑ n, α n * a f n) * (starRingEnd ℂ) (∑ n, α n * a f n)
      = ∑ n, ∑ m, (α n * (starRingEnd ℂ) (α m)) * (a f n * (starRingEnd ℂ) (a f m)) := by
    intro f
    rw [map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by
      rw [map_mul]; ring
  rw [Complex.ofReal_sum, Finset.sum_congr rfl fun f _ => h1 f,
    Finset.sum_congr rfl fun f _ => h2 f, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold K
  rw [Finset.mul_sum]

theorem schur {c : X → X → ℝ} {Λ : ℝ} (hc : ∀ n m, 0 ≤ c n m) (hsym : ∀ n m, c m n = c n m)
    (hrow : ∀ n, ∑ m, c n m ≤ Λ) (x : X → ℝ) (_hx : ∀ n, 0 ≤ x n) :
    ∑ n, ∑ m, x n * x m * c n m ≤ Λ * ∑ n, x n ^ 2 := by
  have step : ∑ n, ∑ m, x n * x m * c n m
      ≤ ∑ n, ∑ m, (x n ^ 2 + x m ^ 2) / 2 * c n m := by
    refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hc n m)
    nlinarith [sq_nonneg (x n - x m)]
  have inner : ∀ n : X, ∑ m, (x n ^ 2 + x m ^ 2) / 2 * c n m
      = (∑ m, x n ^ 2 * c n m) / 2 + (∑ m, x m ^ 2 * c n m) / 2 := by
    intro n
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have split : ∑ n, ∑ m, (x n ^ 2 + x m ^ 2) / 2 * c n m
      = (∑ n, ∑ m, x n ^ 2 * c n m) / 2 + (∑ n, ∑ m, x m ^ 2 * c n m) / 2 := by
    rw [Finset.sum_congr rfl fun n _ => inner n, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.sum_div]
  have hA : ∑ n, ∑ m, x n ^ 2 * c n m ≤ Λ * ∑ n, x n ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hrow n) (sq_nonneg _)
  have hB : ∑ n, ∑ m, x m ^ 2 * c n m ≤ Λ * ∑ n, x n ^ 2 := by
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have : ∑ n, x m ^ 2 * c n m = x m ^ 2 * ∑ n, c m n := by
      rw [← Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun n _ => (hsym n m).symm ▸ rfl)
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_right (hrow m) (sq_nonneg _)
  linarith [step, split.le, split.ge, hA, hB]

end W3fMo501750

open W3fMo501750 Finset Complex in
theorem OMA.solution : type_of% @OMA.S_mo_501750_c2.main := by
  intro ι X _ _ a Λ hΛ α
  have hnn : (0 : ℝ) ≤ ∑ f, ‖∑ n, α n * a f n‖ ^ 2 :=
    Finset.sum_nonneg fun f _ => sq_nonneg _
  have hre : ∑ f, ‖∑ n, α n * a f n‖ ^ 2
      = ‖((∑ f, ‖∑ n, α n * a f n‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [hre, expand a α]
  calc ‖∑ n, ∑ m, α n * (starRingEnd ℂ) (α m) * K a n m‖
      ≤ ∑ n, ∑ m, ‖α n‖ * ‖α m‖ * ‖K a n m‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj]
    _ ≤ Λ * ∑ n, ‖α n‖ ^ 2 :=
        schur (fun n m => norm_nonneg _) (fun n m => K_symm a n m) hΛ _ fun n => norm_nonneg _
