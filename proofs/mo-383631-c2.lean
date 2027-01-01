import OMAStatements.S_mo_383631_c2
open MeasureTheory Matrix OMA.S_mo_383631_c2
open scoped Matrix ComplexConjugate

private lemma energy {q r : ℕ} (A : Matrix (Fin q) (Fin r) ℂ) :
    0 ≤ (Aᴴ * A).trace.re ∧ ((Aᴴ * A).trace.re = 0 ↔ A = 0) := by
  have h : (Aᴴ * A).trace.re =
      ∑ i : Fin r, ∑ j : Fin q, Complex.normSq (A j i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum]
    congr 1
    ext i
    congr 1
    ext j
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [h]
  have nn (i : Fin r) : 0 ≤ ∑ j : Fin q, Complex.normSq (A j i) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  refine ⟨Finset.sum_nonneg fun i _ => nn i, ?_⟩
  constructor
  · intro hz
    ext j i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).1 hz i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Complex.normSq_nonneg (A j i))).1 hi j (Finset.mem_univ j))
  · intro ha
    simp [ha]

theorem OMA.solution : type_of% @OMA.S_mo_383631_c2.main := by
  intro X _ _ _ _ μ _ _ n r q c K U B S hr hn hS hU gauss he
  have scalar (m : ℕ) :
      (Matrix.trace ((c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))).re = c * (m : ℝ) := by
    simp [Matrix.trace_smul, Matrix.trace_one]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hr.trans hn
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hK : slope μ K = c := by
    unfold slope
    simp only [he, scalar, integral_const, probReal_univ, one_smul, mul_div_cancel_right₀ _ hn'.ne']
  have reduction (x : X) :
      S x = (c : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - (B x)ᴴ * B x := by
    rw [gauss, he, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
  let e := fun x => c * (r : ℝ) - (S x).trace.re
  have formula (x : X) : e x = ((B x)ᴴ * B x).trace.re := by
    dsimp [e]
    rw [reduction, Matrix.trace_sub, Complex.sub_re, scalar, sub_sub_cancel]
  have nn : 0 ≤ e := fun x => by rw [formula]; exact (energy (B x)).1
  have ce : Continuous e := continuous_const.sub hS
  have ie : Integrable e μ := ce.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have val : (∫ x, e x ∂μ) = c * (r : ℝ) - ∫ x, (S x).trace.re ∂μ := by
    unfold e
    rw [integral_sub (integrable_const _) (hS.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), integral_const, probReal_univ, one_smul]
  have eq : slope μ S = c ↔ ∀ x, B x = 0 := by
    unfold slope
    rw [div_eq_iff hr'.ne', eq_comm, ← sub_eq_zero, ← val]
    constructor
    · intro hz x
      apply (energy _).2.mp
      rw [← formula]
      by_contra hx
      exact (integral_pos_of_integrable_nonneg_nonzero ce ie nn hx).ne' hz
    · intro hb
      simp [show e = 0 from funext fun x => (formula x).trans ((energy _).2.mpr (hb x))]
  rw [hK]
  refine ⟨rfl, (div_le_iff₀ hr').mpr ?_, eq, ?_⟩
  · exact sub_nonneg.mp (val ▸ integral_nonneg nn : 0 ≤ c * (r : ℝ) - ∫ x, (S x).trace.re ∂μ)
  · intro h x
    simp [reduction, eq.mp h x]
