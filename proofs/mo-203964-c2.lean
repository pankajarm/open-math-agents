import OMAStatements.S_mo_203964_c2
import Mathlib

namespace X2_203964
open OMA.S_mo_203964_c2 Filter Topology

lemma hasDeriv_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : (Real.sinh / Real.cosh) = Real.tanh := by
    funext y; simp [Real.tanh_eq_sinh_div_cosh]
  rw [e] at h
  have e2 : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have := Real.cosh_sq x
    nlinarith
  rwa [e2] at h

lemma abs_tanh_le (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.tanh)
    (f' := fun x => 1 / Real.cosh x ^ 2) (C := 1) (s := Set.univ) (x := 0) (y := x)
    (fun y _ => (hasDeriv_tanh y).hasDerivWithinAt) (fun y _ => by
      have := Real.one_le_cosh y
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]
      nlinarith) convex_univ trivial trivial
  simpa using h

lemma len_eq {n : ℕ} (v : Fin n → ℝ) : len v = ‖WithLp.toLp 2 v‖ := by
  simp [len, EuclideanSpace.norm_eq]

lemma len_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ len v := Real.sqrt_nonneg _

lemma len_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : len (c • v) = |c| * len v := by
  rw [len_eq, len_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma len_pos {n : ℕ} {v : Fin n → ℝ} (h : v ≠ 0) : 0 < len v := by
  rw [len_eq, norm_pos_iff]
  intro h0; apply h
  simpa using h0

lemma len_cont {n : ℕ} : Continuous (len : (Fin n → ℝ) → ℝ) := by
  unfold len; fun_prop

lemma len_tanh {n : ℕ} (x : Fin n → ℝ) : len (fun i => Real.tanh (x i)) ≤ len x := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  exact sq_le_sq.2 (abs_tanh_le _)

lemma lower {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (v : Fin n → ℝ) (hv : v ≠ 0)
    (h : J.mulVec v = μ • v) : ENNReal.ofReal |μ| ≤ M J := by
  refine le_iInf₂ fun K hK => ?_
  have hKv : K.mulVec v ≠ 0 := by
    intro h0
    apply hv
    exact Matrix.mulVec_injective_of_isUnit hK (by simpa using h0)
  have hp := len_pos hKv
  have h1 : Tendsto (fun t : ℝ => fun i => t⁻¹ * Real.tanh (t * v i)) (𝓝[≠] 0) (𝓝 v) := by
    rw [tendsto_pi_nhds]
    intro i
    have hd : HasDerivAt (fun t : ℝ => Real.tanh (t * v i)) (v i) 0 := by
      have a := (hasDeriv_tanh (0 * v i)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (v i))
      simpa [Function.comp_def] using a
    have := hd.tendsto_slope_zero
    simpa using this
  have h2 : Tendsto (fun t : ℝ =>
      len (K.mulVec (J.mulVec fun i => t⁻¹ * Real.tanh (t * v i))) / len (K.mulVec v))
      (𝓝[≠] 0) (𝓝 |μ|) := by
    have hc : Continuous fun w : Fin n → ℝ => len (K.mulVec (J.mulVec w)) / len (K.mulVec v) := by
      apply Continuous.div_const
      exact len_cont.comp (by fun_prop)
    have := (hc.tendsto v).comp h1
    rw [h, Matrix.mulVec_smul, len_smul, mul_div_assoc, div_self hp.ne', mul_one] at this
    exact this
  have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h2
  refine le_of_tendsto h3 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  refine le_trans (le_of_eq ?_) (le_iSup _ (t • v))
  simp only [Function.comp]
  congr 1
  have e : (fun i => t⁻¹ * Real.tanh (t * v i)) = t⁻¹ • fun i => Real.tanh ((t • v) i) := by
    funext i; simp
  rw [e, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, len_smul, len_smul, abs_inv]
  have : |t| ≠ 0 := abs_ne_zero.2 ht
  field_simp

lemma upper {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (h : ∀ v, len (J.mulVec v) ≤ c * len v) : gain J 1 ≤ ENNReal.ofReal c := by
  refine iSup_le fun x => ?_
  rw [Matrix.one_mulVec, Matrix.one_mulVec]
  by_cases hx : x = 0
  · subst hx; simp [len]
  have hp := len_pos hx
  have hc : 0 ≤ c := by
    have := (len_nonneg _).trans (h x)
    by_contra hc
    nlinarith [not_le.1 hc]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hp]
  exact (h _).trans (mul_le_mul_of_nonneg_left (len_tanh x) hc)

lemma M_le {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : M J ≤ gain J 1 := iInf₂_le 1 isUnit_one

lemma symm_bound {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsHermitian) (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ i, |hJ.eigenvalues i| ≤ c) (v : Fin n → ℝ) : len (J.mulVec v) ≤ c * len v := by
  rw [len_eq, len_eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← hJ.eigenvectorBasis.sum_sq_norm_inner_right, ← hJ.eigenvectorBasis.sum_sq_norm_inner_right,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have : inner ℝ (hJ.eigenvectorBasis i) (WithLp.toLp 2 (J.mulVec v))
      = hJ.eigenvalues i * inner ℝ (hJ.eigenvectorBasis i) (WithLp.toLp 2 v) := by
    have e := hJ.mulVec_eigenvectorBasis i
    have hT : J.transpose = J := (Matrix.conjTranspose_eq_transpose_of_trivial J).symm.trans hJ
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, e, smul_dotProduct,
      dotProduct_comm, smul_eq_mul]
  rw [this, norm_mul, mul_pow]
  gcongr
  exact hb i

end X2_203964

open OMA.S_mo_203964_c2 X2_203964 in
theorem OMA.solution : type_of% @OMA.S_mo_203964_c2.main := by
  refine ⟨fun n J => ⟨fun μ v hv h => lower J μ v hv h, fun c h => (M_le J).trans (upper J c h)⟩, ?_⟩
  intro n J hn hs
  have hJ : J.IsHermitian := (Matrix.conjTranspose_eq_transpose_of_trivial J).trans hs
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |hJ.eigenvalues i|
  have hv : ((hJ.eigenvectorBasis i : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) ≠ 0 := by
    intro h0
    apply hJ.eigenvectorBasis.orthonormal.ne_zero i
    ext j; exact congrFun h0 j
  have he := hJ.mulVec_eigenvectorBasis i
  have hb := symm_bound J hJ _ (abs_nonneg _) hi
  have hlow := lower J _ _ hv he
  have hup := upper J _ hb
  refine ⟨le_antisymm (M_le J) (hup.trans hlow), hJ.eigenvalues i, ⟨_, hv, he⟩, ?_,
    le_antisymm ((M_le J).trans hup) hlow⟩
  intro ν w hw h
  have := hb w
  rw [h, len_smul] at this
  exact le_of_mul_le_mul_right this (len_pos hw)
