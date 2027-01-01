import OMAStatements.S_mo_385690_c2
import Mathlib

namespace DualSobolev

open MeasureTheory SchwartzMap Laplacian LineDeriv OMA.S_mo_385690_c2

variable {n : ℕ}

private noncomputable abbrev bs (n : ℕ) : OrthonormalBasis (Fin n) ℝ (E n) :=
  EuclideanSpace.basisFun (Fin n) ℝ

private lemma int_mul (f g : 𝓢(E n, ℝ)) : Integrable fun x => f x * g x :=
  (pairing (ContinuousLinearMap.mul ℝ ℝ) f g).integrable

/-- The Dirichlet form. -/
private noncomputable def dir (f g : 𝓢(E n, ℝ)) : ℝ :=
  ∑ i, ∫ x, (∂_{bs n i} f : 𝓢(E n, ℝ)) x * (∂_{bs n i} g : 𝓢(E n, ℝ)) x

private lemma norm_sq_eq (L : E n →L[ℝ] ℝ) : ‖L‖ ^ 2 = ∑ i, L (bs n i) * L (bs n i) := by
  have h := (bs n).sum_sq_norm_inner_right ((InnerProductSpace.toDual ℝ (E n)).symm L)
  rw [LinearIsometryEquiv.norm_map] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, Real.norm_eq_abs, sq_abs, sq]

private lemma grad_sq (u : 𝓢(E n, ℝ)) : gradNorm u ^ 2 = dir u u := by
  rw [gradNorm, Real.sq_sqrt (integral_nonneg fun x => by positivity), dir,
    ← integral_finsetSum _ fun i _ => int_mul _ _]
  exact integral_congr_ae (.of_forall fun x => norm_sq_eq _)

private lemma grad_nonneg (u : 𝓢(E n, ℝ)) : 0 ≤ gradNorm u := Real.sqrt_nonneg _

private lemma parts (f u : 𝓢(E n, ℝ)) : ∫ x, f x * (Δ u) x = -dir f u := by
  have h : ∀ x, f x * (Δ u) x = ∑ i, f x * (∂_{bs n i} (∂_{bs n i} u) : 𝓢(E n, ℝ)) x := fun x => by
    rw [laplacian_eq_sum (bs n), sum_apply, Finset.mul_sum]
  simp only [h]
  rw [integral_finsetSum _ fun i _ => int_mul _ _, dir, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_mul_lineDerivOp_right_eq_neg_left _ _ _

/-- Cauchy-Schwarz for the Dirichlet form. -/
private lemma dir_le (f u : 𝓢(E n, ℝ)) : |dir f u| ≤ gradNorm u * gradNorm f := by
  have key : ∀ s : ℝ, 0 ≤ dir u u * (s * s) + (2 * dir f u) * s + dir f f := by
    intro s
    have : dir u u * (s * s) + (2 * dir f u) * s + dir f f
        = ∑ i, ∫ x, ((∂_{bs n i} f : 𝓢(E n, ℝ)) x + s * (∂_{bs n i} u : 𝓢(E n, ℝ)) x) ^ 2 := by
      simp only [dir, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      set a : 𝓢(E n, ℝ) := ∂_{bs n i} f
      set b : 𝓢(E n, ℝ) := ∂_{bs n i} u
      have e : ∀ x, (a x + s * b x) ^ 2
          = (b x * b x) * (s * s) + 2 * (a x * b x) * s + a x * a x := fun x => by ring
      simp only [e]
      have i1 := (int_mul b b).mul_const (s * s)
      have i2 := ((int_mul a b).const_mul 2).mul_const s
      have i3 : Integrable fun x => b x * b x * (s * s) + 2 * (a x * b x) * s := i1.add i2
      rw [integral_add i3 (int_mul a a), integral_add i1 i2, integral_mul_const,
        integral_mul_const, integral_const_mul]
    rw [this]
    exact Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
  have hd := discrim_le_zero key
  rw [discrim, ← grad_sq, ← grad_sq] at hd
  apply abs_le_of_sq_le_sq _ (mul_nonneg (grad_nonneg u) (grad_nonneg f))
  nlinarith

private lemma le_of_sq_le {g M : ℝ} (hg : 0 ≤ g) (hM : 0 ≤ M) (h : g ^ 2 ≤ M * g) : g ≤ M := by
  rcases hg.eq_or_lt with h0 | h0
  · rwa [← h0]
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h0

private lemma dual_lap (u : 𝓢(E n, ℝ)) : IsDualNorm (Δ u) (gradNorm u) := by
  refine ⟨⟨grad_nonneg u, fun φ => ?_⟩, fun M hM => ?_⟩
  · rw [parts, abs_neg]; exact dir_le φ u
  · have h := hM.2 u
    rw [parts, abs_neg, ← grad_sq, abs_of_nonneg (sq_nonneg _)] at h
    exact le_of_sq_le (grad_nonneg u) hM.1 h

private lemma grad_smul (c : ℝ) (hc : 0 ≤ c) (u : 𝓢(E n, ℝ)) :
    gradNorm (c • u) = c * gradNorm u := by
  have h : gradNorm (c • u) ^ 2 = (c * gradNorm u) ^ 2 := by
    rw [grad_sq, mul_pow, grad_sq, dir, dir, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lineDerivOp_smul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [smul_apply, smul_eq_mul]
    ring
  exact (pow_left_inj₀ (grad_nonneg _) (mul_nonneg hc (grad_nonneg _)) two_ne_zero).mp h

/-- There is a Schwartz function whose gradient does not vanish. -/
private lemma exists_grad_pos (hn : 1 ≤ n) : ∃ u : 𝓢(E n, ℝ), 0 < gradNorm u := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let b : ContDiffBump (0 : E n) := ⟨1, 2, one_pos, one_lt_two⟩
  let u : 𝓢(E n, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hu : ∀ x, u x = b x := fun x => rfl
  refine ⟨u, (grad_nonneg u).lt_of_ne fun h0 => ?_⟩
  have hi : Integrable fun x => ‖fderiv ℝ u x‖ ^ 2 := by
    have : (fun x => ‖fderiv ℝ u x‖ ^ 2) = fun x => ∑ i,
        (∂_{bs n i} u : 𝓢(E n, ℝ)) x * (∂_{bs n i} u : 𝓢(E n, ℝ)) x := funext fun x => norm_sq_eq _
    rw [this]
    exact integrable_finsetSum _ fun i _ => int_mul _ _
  have h1 : ∫ x, ‖fderiv ℝ u x‖ ^ 2 = 0 := by
    have hp : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    have := Real.sq_sqrt hp
    rw [← this]
    change gradNorm u ^ 2 = 0
    rw [← h0]; norm_num
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).mp h1
  have hc : Continuous fun x => ‖fderiv ℝ u x‖ ^ 2 :=
    ((fderivCLM ℝ (E n) ℝ u).continuous.norm).pow 2
  have h3 := (hc.ae_eq_iff_eq volume continuous_const).mp h2
  have h4 : ∀ x, fderiv ℝ u x = 0 := fun x => by
    have : ‖fderiv ℝ u x‖ ^ 2 = (0 : ℝ) := congrFun h3 x
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  obtain ⟨y, hy⟩ := exists_norm_eq (E n) (show (0 : ℝ) ≤ 2 by norm_num)
  have h5 := is_const_of_fderiv_eq_zero u.differentiable h4 0 y
  rw [hu, hu, b.one_of_mem_closedBall (by simp [b]), b.zero_of_le_dist (by simp [b, hy])] at h5
  exact one_ne_zero h5

private lemma exponent (hn : 1 ≤ n) {α C : ℝ}
    (h : ∀ (u : 𝓢(E n, ℝ)) (M : ℝ), IsDualNorm (Δ u) M → gradNorm u ≤ C * M ^ α) : α = 1 := by
  by_contra hα
  have hα' : 1 - α ≠ 0 := fun h => hα (by linarith)
  obtain ⟨u, hu⟩ := exists_grad_pos hn
  have hall : ∀ t : ℝ, 0 < t → t ≤ C * t ^ α := by
    intro t ht
    have e : gradNorm ((t / gradNorm u) • u) = t := by
      rw [grad_smul _ (div_pos ht hu).le, div_mul_cancel₀ _ hu.ne']
    have := h _ _ (dual_lap ((t / gradNorm u) • u))
    rwa [e] at this
  have hT : 0 < |C| + 1 := by positivity
  set t := (|C| + 1) ^ (1 / (1 - α)) with ht
  have htpos : 0 < t := Real.rpow_pos_of_pos hT _
  have h1 : t ^ (1 - α) = |C| + 1 := by
    rw [ht, ← Real.rpow_mul hT.le, one_div_mul_cancel hα', Real.rpow_one]
  have h2 := hall t htpos
  have h3 : t = t ^ (1 - α) * t ^ α := by
    rw [← Real.rpow_add htpos]; simp
  have h4 : t ^ (1 - α) * t ^ α ≤ C * t ^ α := by rwa [← h3]
  have h5 := le_of_mul_le_mul_right h4 (Real.rpow_pos_of_pos htpos α)
  rw [h1] at h5
  linarith [le_abs_self C]

private lemma absorbing (u f : 𝓢(E n, ℝ)) (M : ℝ) (hf : ∀ x, 0 ≤ u x * f x)
    (hM : IsDualNorm (Δ u - f) M) : gradNorm u ≤ M := by
  have h := hM.1.2 u
  have e : ∫ x, u x * (Δ u - f) x = -(gradNorm u ^ 2 + ∫ x, u x * f x) := by
    have : ∀ x, u x * (Δ u - f) x = u x * (Δ u) x - u x * f x := fun x => by
      rw [sub_apply]; ring
    simp only [this]
    rw [integral_sub (int_mul _ _) (int_mul _ _), parts, grad_sq]; ring
  have h0 : 0 ≤ ∫ x, u x * f x := integral_nonneg hf
  rw [e, abs_neg, abs_of_nonneg (by positivity)] at h
  exact le_of_sq_le (grad_nonneg u) hM.1.1 (by linarith)

end DualSobolev

open DualSobolev in
theorem OMA.solution : type_of% @OMA.S_mo_385690_c2.main := by
  intro n hn
  refine ⟨dual_lap, fun α => ⟨fun ⟨C, h⟩ => exponent hn h, ?_⟩, absorbing, fun u M hM => ?_⟩
  · rintro rfl
    refine ⟨1, fun u M hM => ?_⟩
    rw [Real.rpow_one, one_mul, hM.unique (dual_lap u)]
  · have h := (le_abs_self _).trans (hM.1.2 u)
    simp only [← sq] at h
    rwa [mul_comm] at h
