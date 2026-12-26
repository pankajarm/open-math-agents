import OMAStatements.S_mo_85925
import Mathlib

namespace OMA_H85925
open OMA.S_mo_85925 Matrix MeasureTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

section proc
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]

lemma score_eq (X Y : Matrix d ι ℝ) (R : Matrix d d ℝ) :
    score X Y R = ∑ j, ∑ i, (R * X) j i * Y j i := by
  unfold score
  rw [← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  rfl

omit [DecidableEq d] in
lemma spread_eq (X : Matrix d ι ℝ) : spread X = (Xᵀ * X).trace := by
  unfold spread
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_apply]; ring

lemma spread_rot (X : Matrix d ι ℝ) {S : Matrix d d ℝ} (hS : Orth S) :
    spread (S * X) = spread X := by
  rw [spread_eq, spread_eq, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᵀ,
    hS.1, Matrix.one_mul]

omit [Fintype d] [DecidableEq d] in
lemma cen_sum [Nonempty ι] (X : Matrix d ι ℝ) (j : d) : ∑ i, centered X j i = 0 := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centered, Matrix.of_apply, Finset.sum_sub_distrib, avg, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

omit [DecidableEq d] in
lemma rcen_sum [Nonempty ι] (S : Matrix d d ℝ) (X : Matrix d ι ℝ) (j : d) :
    ∑ i, (S * centered X) j i = 0 := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, cen_sum, mul_zero, Finset.sum_const_zero]

omit [DecidableEq d] in
lemma mul_cen (S : Matrix d d ℝ) (X : Matrix d ι ℝ) (j : d) (i : ι) :
    (S * X) j i = (S * centered X) j i + (S *ᵥ avg X) j := by
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, centered, Matrix.of_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma resid [Nonempty ι] (X Y : Matrix d ι ℝ) {S : Matrix d d ℝ} (hS : Orth S) (a : ℝ)
    (t : d → ℝ) : OMA.S_mo_85925.residual X Y S a t =
      a ^ 2 * spread (centered X) - 2 * a * score (centered X) (centered Y) S
        + spread (centered Y) + Fintype.card ι * ∑ j, (t j - shift X Y S a j) ^ 2 := by
  rw [← spread_rot (centered X) hS, score_eq]
  unfold OMA.S_mo_85925.residual spread
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := rcen_sum S X j
  have h2 := cen_sum Y j
  have e : ∀ i, (a * (S * X) j i + t j - Y j i) ^ 2 =
      (a ^ 2 * (S * centered X) j i ^ 2 - 2 * a * ((S * centered X) j i * centered Y j i)
        + centered Y j i ^ 2) + (t j - shift X Y S a j) ^ 2
        + (2 * (t j - shift X Y S a j) * a) * (S * centered X) j i
        - (2 * (t j - shift X Y S a j)) * centered Y j i := by
    intro i
    rw [mul_cen S X j i]
    have : Y j i = centered Y j i + avg Y j := by simp [centered]
    rw [this]
    unfold shift
    ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp

omit [DecidableEq d] in
lemma spread_nonneg (X : Matrix d ι ℝ) : 0 ≤ spread X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma score_zero {X : Matrix d ι ℝ} (Y : Matrix d ι ℝ) (h : spread X = 0) (S : Matrix d d ℝ) :
    score X Y S = 0 := by
  have : X = 0 := by
    ext j i
    unfold spread at h
    have h1 : ∑ i, X j i ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg (X j i))).1 h j (Finset.mem_univ _)
    have h2 : X j i ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (X j i))).1 h1 i (Finset.mem_univ _)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  simp [score, this]

lemma bestfit [Nonempty ι] (X Y : Matrix d ι ℝ) {R : Matrix d d ℝ} (hR : ProperRotation R)
    (hm : ∀ S, ProperRotation S →
      score (centered X) (centered Y) S ≤ score (centered X) (centered Y) R) :
    BestFit X Y R := by
  have hs : ∀ a, OMA.S_mo_85925.residual X Y R a (shift X Y R a) = a ^ 2 * spread (centered X)
      - 2 * a * score (centered X) (centered Y) R + spread (centered Y) := by
    intro a; rw [resid X Y hR.1]; simp
  have hge : ∀ S, ProperRotation S → ∀ a : ℝ, 0 ≤ a → ∀ t, a ^ 2 * spread (centered X)
      - 2 * a * score (centered X) (centered Y) R + spread (centered Y) ≤ OMA.S_mo_85925.residual X Y S a t := by
    intro S hS a ha t
    rw [resid X Y hS.1]
    have h1 : 0 ≤ (Fintype.card ι : ℝ) * ∑ j, (t j - shift X Y S a j) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (hm S hS) ha]
  have hp := spread_nonneg (centered X)
  have hz := score_zero (X := centered X) (centered Y)
  unfold BestFit
  intro b
  have hb : b = fitScale X Y R := rfl
  clear_value b
  unfold fitScale at hb
  generalize score (centered X) (centered Y) R = m at *
  generalize hpp : spread (centered X) = p at *
  by_cases h0 : p = 0
  · rw [if_pos h0] at hb
    subst hb
    refine ⟨hR, zero_le_one, ?_, fun h => absurd h one_ne_zero⟩
    intro S hS a ha t
    refine le_trans (le_of_eq ?_) (hge S hS a ha t)
    have : m = 0 := by
      have h1 := hs 1
      have h2 := resid X Y hR.1 1 (shift X Y R 1)
      rw [hz h0 R, hpp] at h2
      simp only [sub_self] at h2
      simp at h2
      linarith
    rw [hs, h0, this]; ring
  · rw [if_neg h0] at hb
    have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm h0)
    refine ⟨hR, by rw [hb]; exact le_max_left _ _, ?_, ?_⟩
    · intro S hS a ha t
      refine le_trans ?_ (hge S hS a ha t)
      rw [hs]
      rcases le_total m 0 with hm0 | hm0
      · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hm0 hp)] at hb
        subst hb
        nlinarith [mul_nonneg ha (neg_nonneg.2 hm0), mul_nonneg (sq_nonneg a) hp]
      · rw [max_eq_right (div_nonneg hm0 hp)] at hb
        have : m = b * p := by rw [hb]; field_simp
        rw [this]
        nlinarith [mul_nonneg (sq_nonneg (a - b)) hp]
    · intro h
      have hm0 : m ≤ 0 := by
        by_contra hc
        push_neg at hc
        have := div_pos hc hp'
        have h2 := le_max_right 0 (m / p)
        rw [← hb, h] at h2
        linarith
      constructor
      · have : Continuous fun a => OMA.S_mo_85925.residual X Y R a (shift X Y R a) := by
          simp only [hs]; fun_prop
        exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · intro S hS a ha t
        refine lt_of_lt_of_le ?_ (hge S hS a ha.le t)
        rw [hs]
        nlinarith [mul_nonneg ha.le (neg_nonneg.2 hm0), mul_pos (pow_pos ha 2) hp']

omit [DecidableEq d] in
lemma entry_le [DecidableEq d] {R : Matrix d d ℝ} (h : Orth R) (j k : d) : |R j k| ≤ 1 := by
  have h1 := congrFun (congrFun h.1 k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 := Finset.single_le_sum (f := fun j => Rᵀ k j * R j k)
    (fun j _ => by simpa using mul_self_nonneg (R j k)) (Finset.mem_univ j)
  simp only [Matrix.transpose_apply] at h1 h2
  rw [h1] at h2
  exact abs_le_one_iff_mul_self_le_one.2 h2

lemma compactSO : IsCompact {R : Matrix d d ℝ | ProperRotation R} := by
  have hK : IsCompact (Set.pi univ fun _ : d => Set.pi univ fun _ : d => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset (X := Matrix d d ℝ) hK ?_ ?_
  · unfold ProperRotation Orth
    refine IsClosed.and (IsClosed.and ?_ ?_) ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (Continuous.matrix_det continuous_id) continuous_const
  · intro R hR j _ k _
    exact abs_le.1 (entry_le hR.1 j k)

lemma part1 [Nonempty ι] (X Y : Matrix d ι ℝ) : ∃ R, BestFit X Y R := by
  have hc : Continuous fun R : Matrix d d ℝ => score (centered X) (centered Y) R := by
    unfold score
    exact Continuous.matrix_trace (by fun_prop)
  obtain ⟨R, hR, h⟩ := (compactSO (d := d)).exists_isMaxOn ⟨1, by simp [ProperRotation, Orth]⟩
    hc.continuousOn
  exact ⟨R, bestfit X Y hR fun S hS => h hS⟩

lemma tr_le {Q : Matrix d d ℝ} (h : Orth Q) : Q.trace ≤ Fintype.card d := by
  have : Q.trace ≤ ∑ _j : d, (1 : ℝ) :=
    Finset.sum_le_sum fun j _ => (abs_le.1 (entry_le h j j)).2
  simpa using this

lemma tr_neg {Q : Matrix d d ℝ} (h : Orth Q) (hd : Q.det = -1) :
    Q.trace ≤ Fintype.card d - 2 := by
  have h0 : (Q + 1).det = 0 := by
    have e : Q + 1 = Q * (1 + Q)ᵀ := by
      rw [Matrix.transpose_add, Matrix.mul_add, h.2]; simp
    have e2 := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_transpose, hd, add_comm 1 Q] at e2
    linarith
  obtain ⟨u, hu, hu2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hq : Q *ᵥ u = -u := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hu2
    exact eq_neg_of_add_eq_zero_left hu2
  have hqt : Qᵀ *ᵥ u = -u := by
    have := congrArg (fun x => Qᵀ *ᵥ x) hq
    simp only [Matrix.mulVec_mulVec, h.1, Matrix.one_mulVec, Matrix.mulVec_neg] at this
    rw [eq_neg_iff_add_eq_zero, add_comm]
    nth_rewrite 1 [this]
    exact neg_add_cancel _
  have hn : 0 < u ⬝ᵥ u := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    (fun h => hu (dotProduct_self_eq_zero.1 h.symm))
  set c : ℝ := 2 / (u ⬝ᵥ u) with hc
  have hcn : c * (u ⬝ᵥ u) = 2 := by rw [hc]; field_simp
  have k1 : Qᵀ * vecMulVec u u = - vecMulVec u u := by
    rw [Matrix.mul_vecMulVec, hqt, Matrix.neg_vecMulVec]
  have k2 : vecMulVec u u * Q = - vecMulVec u u := by
    rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hqt, Matrix.vecMulVec_neg]
  have k3 : vecMulVec u u * vecMulVec u u = (u ⬝ᵥ u) • vecMulVec u u := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, dotProduct,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have k4 : (vecMulVec u u)ᵀ = vecMulVec u u := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  have hM : (Q + c • vecMulVec u u)ᵀ * (Q + c • vecMulVec u u) = 1 := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, k4, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, h.1, Matrix.mul_smul, k1, Matrix.smul_mul, k2, Matrix.smul_mul,
      Matrix.mul_smul, k3]
    have e : (c * c) • (u ⬝ᵥ u) • vecMulVec u u = (2 * c) • vecMulVec u u := by
      rw [smul_smul, ← hcn]; congr 1; ring
    rw [smul_smul c c, e]
    module
  have := tr_le (Q := Q + c • vecMulVec u u) ⟨hM, mul_eq_one_comm.1 hM⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul, hcn] at this
  linarith

lemma orth_mul {A B : Matrix d d ℝ} (hA : Orth A) (hB : Orth B) : Orth (A * B) := by
  constructor
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA.1, Matrix.one_mul, hB.1]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB.2, Matrix.one_mul, hA.2]

lemma orth_t {A : Matrix d d ℝ} (hA : Orth A) : Orth Aᵀ := by
  constructor
  · rw [Matrix.transpose_transpose]; exact hA.2
  · rw [Matrix.transpose_transpose]; exact hA.1

lemma orth_det {A : Matrix d d ℝ} (hA : Orth A) : A.det = 1 ∨ A.det = -1 := by
  have := congrArg Matrix.det hA.1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  exact mul_self_eq_one_iff.1 this

lemma part2 [Nonempty ι] (X Y : Matrix d ι ℝ) (U V : Matrix d d ℝ) (s : d → ℝ) (k : d)
    (h : Factors (centered X) (centered Y) U V s k) : BestFit X Y (fitRotation U V k) := by
  obtain ⟨hU, hV, hk, hs, hf⟩ := h
  have hδ : U.det * V.det = 1 ∨ U.det * V.det = -1 := by
    rcases orth_det hU with h1 | h1 <;> rcases orth_det hV with h2 | h2 <;> simp [h1, h2]
  have hδ2 : (U.det * V.det) * (U.det * V.det) = 1 := mul_self_eq_one_iff.2 hδ
  have hD : Orth (diagonal (signs k (U.det * V.det))) := by
    have : diagonal (signs k (U.det * V.det)) * diagonal (signs k (U.det * V.det)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext j
      unfold signs
      split_ifs
      · exact hδ2
      · simp
    constructor <;> rw [Matrix.diagonal_transpose] <;> exact this
  have hdet : (diagonal (signs k (U.det * V.det))).det = U.det * V.det := by
    rw [Matrix.det_diagonal]
    unfold signs
    simp
  have hP : ProperRotation (fitRotation U V k) := by
    refine ⟨orth_mul (orth_mul hU hD) (orth_t hV), ?_⟩
    unfold fitRotation
    rw [Matrix.det_mul, Matrix.det_mul, hdet, Matrix.det_transpose]
    linarith
  have hsc : ∀ S : Matrix d d ℝ, score (centered X) (centered Y) S =
      ∑ j, (Uᵀ * S * V) j j * s j := by
    intro S
    unfold score
    rw [hf, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  refine bestfit X Y hP fun S hS => ?_
  rw [hsc, hsc]
  have e : Uᵀ * fitRotation U V k * V = diagonal (signs k (U.det * V.det)) := by
    unfold fitRotation
    rw [Matrix.mul_assoc, Matrix.mul_assoc (U * _), hV.1, Matrix.mul_one, ← Matrix.mul_assoc, hU.1,
      Matrix.one_mul]
  rw [e]
  have hQ : Orth (Uᵀ * S * V) := orth_mul (orth_mul (orth_t hU) hS.1) hV
  have hQd : (Uᵀ * S * V).det = U.det * V.det := by
    rw [Matrix.det_mul, Matrix.det_mul, hS.2, Matrix.det_transpose, mul_one]
  generalize Uᵀ * S * V = Q at *
  simp only [Matrix.diagonal_apply_eq]
  have hq1 : ∀ j, Q j j ≤ 1 := fun j => (abs_le.1 (entry_le hQ j j)).2
  rcases hδ with h1 | h1
  · rw [h1]
    refine Finset.sum_le_sum fun j _ => ?_
    have : signs k 1 j = 1 := by simp [signs]
    rw [this]
    exact mul_le_mul_of_nonneg_right (hq1 j) (hk.trans (hs j))
  · rw [h1] at hQd ⊢
    have ht := tr_neg hQ hQd
    have a1 : ∑ j, (1 - Q j j) * s k ≤ ∑ j, (1 - Q j j) * s j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hs j) (by linarith [hq1 j])
    have a2 : ∑ j, (1 - Q j j) * s k = (Fintype.card d - Q.trace) * s k := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]; simp [Matrix.trace]
    have a3 : ∑ j, signs k (-1) j * s j = ∑ j, s j - 2 * s k := by
      have : ∀ j, signs k (-1) j * s j = s j - if j = k then 2 * s k else 0 := by
        intro j
        unfold signs
        split_ifs with hj
        · subst hj; ring
        · ring
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib]
      simp
    have a4 : ∑ j, (1 - Q j j) * s j = ∑ j, s j - ∑ j, Q j j * s j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [a3]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ Fintype.card d - 2 - Q.trace by linarith) hk]

end proc

section var
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma head_cont {v : ℝ → E} (hv : ContinuousOn v (Icc 0 1)) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0) :
    ContinuousOn (heading v) (Icc 0 1) :=
  (hv.norm.inv₀ fun t ht => norm_ne_zero_iff.2 (h0 t ht)).smul hv

lemma norm_der {x w : E} (hx : x ≠ 0) :
    HasDerivAt (fun a : ℝ => ‖x + a • w‖) ⟪‖x‖⁻¹ • x, w⟫ 0 := by
  have h1 : HasDerivAt (fun a : ℝ => x + a • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have h2 := h1.norm_sq.sqrt (by simpa using hx)
  have h3 : (fun a : ℝ => √(‖x + a • w‖ ^ 2)) = fun a : ℝ => ‖x + a • w‖ := by
    ext a; exact Real.sqrt_sq (norm_nonneg _)
  rw [h3] at h2
  convert h2 using 1
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _), real_inner_smul_left]
  field_simp

lemma first_var {v w : ℝ → E} (hv : ContinuousOn v (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0) (hw : ContinuousOn w (Icc 0 1)) :
    HasDerivAt (fun a : ℝ => arc (fun t => v t + a • w t))
      (∫ t in Icc (0 : ℝ) 1, ⟪heading v t, w t⟫) 0 := by
  have hc : ∀ a : ℝ, ContinuousOn (fun t => ‖v t + a • w t‖) (Icc 0 1) :=
    fun a => (hv.add (hw.const_smul a)).norm
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume.restrict (Icc (0 : ℝ) 1))
    (F := fun a t => ‖v t + a • w t‖) (F' := fun t => ⟪heading v t, w t⟫) (x₀ := 0)
    (bound := fun t => ‖w t‖) (s := univ) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun a => (hc a).aestronglyMeasurable measurableSet_Icc
  · exact (hc 0).integrableOn_Icc
  · exact ((head_cont hv h0).inner hw).aestronglyMeasurable measurableSet_Icc
  · refine Eventually.of_forall fun t => LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
    rw [Real.dist_eq, Real.dist_eq]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    simp
  · exact hw.norm.integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact norm_der (h0 t ht)

lemma zero_of_int {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t)
    (hi : ∫ t in Icc (0 : ℝ) 1, f t = 0) : ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Icc).mono h) hf.integrableOn_Icc).1 hi
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one h1 hf continuousOn_const

lemma stat_iff [CompleteSpace E] {v : ℝ → E} (hv : ContinuousOn v (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0) :
    Stationary v ↔ ∃ c : E, ∀ t ∈ Icc (0 : ℝ) 1, heading v t = c := by
  have hh := head_cont hv h0
  constructor
  · intro h
    set c := ∫ t in Icc (0 : ℝ) 1, heading v t with hc
    refine ⟨c, ?_⟩
    have hw : ContinuousOn (fun t => heading v t - c) (Icc 0 1) := hh.sub continuousOn_const
    have hi : ∫ t in Icc (0 : ℝ) 1, (heading v t - c) = 0 := by
      rw [integral_sub hh.integrableOn_Icc continuousOn_const.integrableOn_Icc, ← hc]
      simp
    have h1 := (first_var hv h0 hw).unique (h _ hw hi)
    have h2 : ∫ t in Icc (0 : ℝ) 1, ⟪c, heading v t - c⟫ = 0 := by
      rw [integral_inner hw.integrableOn_Icc, hi, inner_zero_right]
    have h3 : ∫ t in Icc (0 : ℝ) 1, ⟪heading v t - c, heading v t - c⟫ = 0 := by
      simp_rw [inner_sub_left (heading v _) c]
      rw [integral_sub (hh.inner hw).integrableOn_Icc
        (continuousOn_const.inner hw).integrableOn_Icc, h1, h2, sub_zero]
    intro t ht
    have := zero_of_int (hw.inner hw) (fun t _ => real_inner_self_nonneg) h3 t ht
    exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
  · rintro ⟨c, hc⟩ w hw hi
    have := first_var hv h0 hw
    rwa [setIntegral_congr_fun measurableSet_Icc (g := fun t => ⟪c, w t⟫)
      (fun t ht => by simp only [hc t ht]), integral_inner hw.integrableOn_Icc, hi,
      inner_zero_right] at this

lemma ftc [CompleteSpace E] {x v : ℝ → E} (hv : ContinuousOn v (Icc 0 1))
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t) :
    ∫ t in Icc (0 : ℝ) 1, v t = x 1 - x 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
  · rw [uIcc_of_le zero_le_one]; exact hx
  · exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])

lemma len [CompleteSpace E] {v : ℝ → E} (hv : ContinuousOn v (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0) (x : ℝ → E)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t) :
    ‖x 1 - x 0‖ ≤ arc v ∧ (Stationary v → arc v = ‖x 1 - x 0‖) := by
  rw [← ftc hv hx]
  refine ⟨norm_integral_le_integral_norm _, fun hs => ?_⟩
  obtain ⟨c, hc⟩ := (stat_iff hv h0).1 hs
  have hv' : ∀ t ∈ Icc (0 : ℝ) 1, v t = ‖v t‖ • c := by
    intro t ht
    rw [← hc t ht, heading, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (h0 t ht)), one_smul]
  have hc1 : ‖c‖ = 1 := by
    have ht : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rw [← hc 0 ht, heading, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 0 ht))]
  rw [setIntegral_congr_fun measurableSet_Icc hv', integral_smul_const, norm_smul, hc1, mul_one]
  exact (Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).symm

lemma along [CompleteSpace E] {v : ℝ → E} (hv : ContinuousOn v (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0) (u' g : ℝ → E)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (heading v) (u' t) t)
    (hu' : ContDiff ℝ 1 u') (hg : ContDiff ℝ 1 g) :
    StationaryAlong v g ↔ ∀ t ∈ Icc (0 : ℝ) 1, ⟪u' t, g t⟫ = 0 := by
  have hh := head_cont hv h0
  have key : ∀ b : ℝ → ℝ, ContDiff ℝ 1 b → b 0 = 0 → b 1 = 0 →
      HasDerivAt (fun a : ℝ => arc (fun t => v t + a • deriv (fun r => b r • g r) t))
        (-∫ t in Icc (0 : ℝ) 1, b t * ⟪u' t, g t⟫) 0 := by
    intro b hb hb0 hb1
    have hbg : ContDiff ℝ 1 (fun r => b r • g r) := hb.smul hg
    have hw : Continuous (deriv (fun r => b r • g r)) := hbg.continuous_deriv le_rfl
    convert first_var hv h0 hw.continuousOn using 1
    have hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => ⟪heading v t, b t • g t⟫)
        (⟪heading v t, deriv (fun r => b r • g r) t⟫ + ⟪u' t, b t • g t⟫) t := fun t ht =>
      (hu t ht).inner ℝ (hbg.differentiable one_ne_zero t).hasDerivAt
    have c1 : ContinuousOn (fun t => ⟪heading v t, deriv (fun r => b r • g r) t⟫) (Icc 0 1) :=
      hh.inner hw.continuousOn
    have c2 : ContinuousOn (fun t => ⟪u' t, b t • g t⟫) (Icc 0 1) :=
      (hu'.continuous.inner hbg.continuous).continuousOn
    have := ftc (v := fun t => ⟪heading v t, deriv (fun r => b r • g r) t⟫ + ⟪u' t, b t • g t⟫)
      (c1.add c2) hD
    simp only [hb0, hb1, zero_smul, inner_zero_right, sub_zero] at this
    rw [integral_add c1.integrableOn_Icc c2.integrableOn_Icc] at this
    simp only [real_inner_smul_right] at this
    linarith
  constructor
  · intro h
    have hp : ContDiff ℝ 1 (fun t => ⟪u' t, g t⟫) := hu'.inner ℝ hg
    have hb : ContDiff ℝ 1 (fun t : ℝ => t * (1 - t) * ⟪u' t, g t⟫) :=
      (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul hp
    have h1 := (key _ hb (by simp) (by simp)).unique (h _ hb (by simp) (by simp))
    have h2 := zero_of_int (f := fun t : ℝ => t * (1 - t) * ⟪u' t, g t⟫ * ⟪u' t, g t⟫)
      (hb.continuous.mul hp.continuous).continuousOn (fun t ht => by
        rw [mul_assoc]
        exact mul_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (mul_self_nonneg _))
      (neg_eq_zero.1 h1)
    have h3 : EqOn (fun t => ⟪u' t, g t⟫) (fun _ => 0) (Ioo (0 : ℝ) 1) := by
      intro t ht
      have := h2 t ⟨ht.1.le, ht.2.le⟩
      have hpos : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
      simp only [mul_assoc] at this
      rw [← mul_assoc] at this
      simpa using (mul_eq_zero.1 this).resolve_left hpos.ne'
    have h4 := h3.closure hp.continuous continuous_const
    rw [closure_Ioo zero_ne_one] at h4
    exact h4
  · intro h b hb hb0 hb1
    have := key b hb hb0 hb1
    rwa [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ))
      (fun t ht => by simp only [h t ht, mul_zero]), integral_zero, neg_zero] at this

lemma three_norm : ‖threeVelocity‖ = 5 := by
  rw [EuclideanSpace.norm_eq]
  have : ∑ i, ‖threeVelocity i‖ ^ 2 = 5 ^ 2 := by
    simp [threeVelocity, Fintype.sum_prod_type, Fin.sum_univ_succ]
    norm_num
  rw [this]
  exact Real.sqrt_sq (by norm_num)

lemma three : Stationary (fun _ => threeVelocity) ∧ arc (fun _ => threeVelocity) = 5 := by
  constructor
  · refine (stat_iff continuousOn_const fun t _ h => ?_).2 ⟨_, fun t _ => rfl⟩
    have := three_norm
    rw [h, norm_zero] at this
    norm_num at this
  · simp [arc, three_norm]

end var
end OMA_H85925

theorem OMA.solution : type_of% @OMA.S_mo_85925.main :=
  ⟨fun _ _ _ _ _ _ X Y => OMA_H85925.part1 X Y,
   fun _ _ _ _ _ _ X Y U V s k h => OMA_H85925.part2 X Y U V s k h,
   fun _ _ _ _ _ hv h0 => ⟨fun _ hw => OMA_H85925.first_var hv h0 hw,
    OMA_H85925.stat_iff hv h0, OMA_H85925.len hv h0, OMA_H85925.along hv h0⟩,
   OMA_H85925.three⟩
