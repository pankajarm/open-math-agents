import OMAStatements.S_mo_376654
import Mathlib

-- Credit: @pankajarm

theorem OMA.aux_pow_pred (k : ℕ) (x : ℝ) : (k : ℝ) * x ^ (k - 1) * x = k * x ^ k := by
  rcases k with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    ring

theorem OMA.aux_part1 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) (r R t : ℝ) (lam : ℝ → ℝ) (T : ℝ → E) (dT : E)
    (hl : lam t ≠ 0) (hlam : HasDerivAt lam ((r - R) * lam t) t) (hT : HasDerivAt T dT t) :
    HasDerivAt (fun s => (lam s)⁻¹ ^ k * @inner ℝ E _ (T s) (T s))
        ((k : ℝ) * (R - r) * ((lam t)⁻¹ ^ k * @inner ℝ E _ (T t) (T t)) +
          2 * ((lam t)⁻¹ ^ k * @inner ℝ E _ dT (T t))) t := by
  have h1 := (hlam.inv hl).pow k
  have h2 := hT.inner ℝ hT
  have h3 := h1.mul h2
  refine HasDerivAt.congr_deriv (f := fun s => (lam s)⁻¹ ^ k * @inner ℝ E _ (T s) (T s)) h3 ?_
  simp only [Pi.inv_apply, Pi.pow_apply]
  have e1 : ((k : ℝ) * (lam t)⁻¹ ^ (k - 1) * (-((r - R) * lam t) / lam t ^ 2)) =
      (k : ℝ) * (R - r) * (lam t)⁻¹ ^ k := by
    have : -((r - R) * lam t) / lam t ^ 2 = (R - r) * (lam t)⁻¹ := by
      field_simp; ring
    rw [this, show (k : ℝ) * (R - r) * (lam t)⁻¹ ^ k =
      (R - r) * ((k : ℝ) * (lam t)⁻¹ ^ (k - 1) * (lam t)⁻¹) by rw [OMA.aux_pow_pred]; ring]
    ring
  rw [e1, real_inner_comm (T t) dT]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_376654.main := by
  intro E _ _ k r R t lam T dT lapT Q lapNormSq gradNormSq hl hlam hT
  have p1 := OMA.aux_part1 E k r R t lam T dT hl hlam hT
  refine ⟨p1, fun hdT hlap => ?_⟩
  refine p1.congr_deriv ?_
  rw [hdT, inner_add_left, inner_sub_left, real_inner_smul_left, hlap]
  ring
