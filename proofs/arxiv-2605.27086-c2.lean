import OMAStatements.S_arxiv_2605_27086_c2
import Mathlib

namespace EbinLink

open Matrix OMA.S_arxiv_2605_27086_c2
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Jacobi's formula along a curve. -/
lemma jacobi {d : ℕ} {g : ℝ → Matrix (Fin d) (Fin d) ℝ} {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => g s i j) (X i j) t) :
    HasDerivAt (fun s => (g s).det) ((adjugate (g t) * X).trace) t := by
  have h1 : HasDerivAt (fun s => (g s).det) (∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, g t (σ j) j) • X (σ i) i) t := by
    simp only [Matrix.det_apply']
    refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.const_mul _ ?_
    exact HasDerivAt.fun_finsetProd fun i _ => h (σ i) i
  refine h1.congr_deriv ?_
  have h2 : (adjugate (g t) * X).trace = ∑ i, ((g t).updateCol i (fun k => X k i)).det := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]; rfl
  rw [h2]
  simp only [Matrix.det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  rw [Matrix.updateCol_self, smul_eq_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]

/-- `(tr g⁻¹X)² ≤ d tr (g⁻¹X)²` for `g` positive definite and `X` symmetric. -/
lemma trace_sq {d : ℕ} (g X : Matrix (Fin d) (Fin d) ℝ) (hg : g.PosDef) (hX : X.IsSymm) :
    (g⁻¹ * X).trace ^ 2 ≤ d * (g⁻¹ * X * g⁻¹ * X).trace := by
  obtain ⟨B, hB, hgB⟩ : ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B ∧ g = Bᵀ * B := by
    have h1 := (Matrix.isStrictlyPositive_iff_posDef.2 hg)
    obtain ⟨B, hB, h2⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h1
    exact ⟨B, hB, by rw [h2, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).1 hB
  have b1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hBd
  have b2 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hBd
  set T := B⁻¹ᵀ * X * B⁻¹ with hT
  have hTs : Tᵀ = T := by
    rw [hT]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hX.eq, Matrix.mul_assoc]
  have hS : g⁻¹ * X = B⁻¹ * T * B := by
    rw [hgB, Matrix.mul_inv_rev, hT, Matrix.transpose_nonsing_inv]
    simp only [Matrix.mul_assoc, b1, Matrix.mul_one]
  have e1 : (g⁻¹ * X).trace = T.trace := by
    rw [hS, Matrix.trace_mul_comm, ← Matrix.mul_assoc, b2, Matrix.one_mul]
  have e2 : (g⁻¹ * X * g⁻¹ * X).trace = (T * T).trace := by
    rw [Matrix.mul_assoc (g⁻¹ * X), hS]
    have : B⁻¹ * T * B * (B⁻¹ * T * B) = B⁻¹ * (T * T * B) := by
      calc _ = B⁻¹ * T * (B * B⁻¹) * T * B := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [b2]; simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, b2, Matrix.mul_one]
  have e3 : ∑ i, T i i ^ 2 ≤ (T * T).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    have : ∀ j, T i j * T j i = T i j ^ 2 := fun j => by
      have := congrFun (congrFun hTs i) j; rw [Matrix.transpose_apply] at this; rw [this]; ring
    simp only [this]
    exact Finset.single_le_sum (f := fun j => T i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [e1, e2]
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => T i i)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.trans (mul_le_mul_of_nonneg_left e3 (Nat.cast_nonneg d))

lemma vol_pos {d : ℕ} {g : Matrix (Fin d) (Fin d) ℝ} (hg : g.PosDef) : 0 < vol g := Real.sqrt_pos.2 hg.det_pos

lemma adj_eq {d : ℕ} {g : Matrix (Fin d) (Fin d) ℝ} (hg : g.PosDef) (X : Matrix (Fin d) (Fin d) ℝ) :
    (adjugate g * X).trace = g.det * (g⁻¹ * X).trace := by
  have h : g.det ≠ 0 := hg.det_pos.ne'
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_inv_cancel_left₀ h]

lemma lower {d : ℕ} (hd : 1 ≤ d) {g0 g1 : Matrix (Fin d) (Fin d) ℝ} {g g' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hp : IsPath g0 g1 g g') :
    4 / d * (Real.sqrt (vol g0) - Real.sqrt (vol g1)) ^ 2 ≤ energy g g' := by
  obtain ⟨h0, h1, h⟩ := hp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let s : ℝ → ℝ := fun t => Real.sqrt (vol (g t))
  let s' : ℝ → ℝ := fun t => 1 / 4 * (g' t |> fun X => ((g t)⁻¹ * X).trace) * s t
  have hs : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt s (s' t) t := by
    intro t ht
    have hpd := (h t ht).1
    have hv := vol_pos hpd
    have h2 := (jacobi fun i j => ((h t ht).2.2 i j).1)
    have h3 := (h2.sqrt hpd.det_pos.ne').sqrt hv.ne'
    refine h3.congr_deriv ?_
    rw [adj_eq hpd]
    have e1 : (g t).det = vol (g t) ^ 2 := (Real.sq_sqrt hpd.det_pos.le).symm
    have e2 : vol (g t) = s t ^ 2 := (Real.sq_sqrt hv.le).symm
    have e3 : 0 < s t := Real.sqrt_pos.2 hv
    change (g t).det * ((g t)⁻¹ * g' t).trace / (2 * vol (g t)) / (2 * s t) = 1 / 4 * ((g t)⁻¹ * g' t).trace * s t
    rw [e1, e2]; field_simp; ring
  -- continuity of the integrands on `[0,1]`
  have cg : ContinuousOn g (Set.Icc 0 1) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => fun t ht => ?_
    exact ((h t ht).2.2 i j).1.continuousAt.continuousWithinAt
  have cg' : ContinuousOn g' (Set.Icc 0 1) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => fun t ht => ((h t ht).2.2 i j).2
  have cinv : ContinuousOn (fun t => (g t)⁻¹) (Set.Icc 0 1) := by
    have : ∀ t ∈ Set.Icc (0:ℝ) 1, (g t)⁻¹ = (g t).det⁻¹ • adjugate (g t) := fun t _ => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    refine ContinuousOn.congr ?_ this
    refine ContinuousOn.smul (ContinuousOn.inv₀ ?_ fun t ht => (h t ht).1.det_pos.ne') ?_
    · exact (Continuous.matrix_det continuous_id).comp_continuousOn cg
    · exact (Continuous.matrix_adjugate continuous_id).comp_continuousOn cg
  have ctr : ContinuousOn (fun t => ((g t)⁻¹ * g' t).trace) (Set.Icc 0 1) :=
    (Continuous.matrix_trace continuous_id).comp_continuousOn (cinv.mul cg')
  have cv : ContinuousOn (fun t => vol (g t)) (Set.Icc 0 1) :=
    Real.continuous_sqrt.comp_continuousOn ((Continuous.matrix_det continuous_id).comp_continuousOn cg)
  have cs : ContinuousOn s (Set.Icc 0 1) := Real.continuous_sqrt.comp_continuousOn cv
  have cs' : ContinuousOn s' (Set.Icc 0 1) := (continuousOn_const.mul ctr).mul cs
  have cE : ContinuousOn (fun t => 1 / 4 * ((g t)⁻¹ * g' t * (g t)⁻¹ * g' t).trace * vol (g t)) (Set.Icc 0 1) :=
    (continuousOn_const.mul ((Continuous.matrix_trace continuous_id).comp_continuousOn
      (((cinv.mul cg').mul cinv).mul cg'))).mul cv
  have u : Set.uIcc (0:ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have i1 : IntervalIntegrable s' MeasureTheory.volume 0 1 := ContinuousOn.intervalIntegrable (by rw [u]; exact cs')
  have i2 : IntervalIntegrable (fun t => s' t ^ 2) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [u]; exact cs'.pow 2)
  have i3 : IntervalIntegrable (fun t => 1 / 4 * ((g t)⁻¹ * g' t * (g t)⁻¹ * g' t).trace * vol (g t))
      MeasureTheory.volume 0 1 := ContinuousOn.intervalIntegrable (by rw [u]; exact cE)
  have hint : ∫ t in (0:ℝ)..1, s' t = s 1 - s 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hs t (by rwa [u] at ht)) i1
  have hcs : (s 1 - s 0) ^ 2 ≤ ∫ t in (0:ℝ)..1, s' t ^ 2 := by
    have h3 : 0 ≤ ∫ t in (0:ℝ)..1, (s' t - (s 1 - s 0)) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun y _ => sq_nonneg _
    have e : ∀ t, (s' t - (s 1 - s 0)) ^ 2 = s' t ^ 2 - 2 * (s 1 - s 0) * s' t + (s 1 - s 0) ^ 2 := fun t => by ring
    simp_rw [e] at h3
    rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul, hint] at h3
    simp at h3; nlinarith
  have hmono : ∫ t in (0:ℝ)..1, 4 / d * s' t ^ 2 ≤ energy g g' := by
    refine intervalIntegral.integral_mono_on zero_le_one (i2.const_mul _) i3 fun t ht => ?_
    have hv := vol_pos (h t ht).1
    have h3 := trace_sq (g t) (g' t) (h t ht).1 (h t ht).2.1
    have e2 : s t ^ 2 = vol (g t) := Real.sq_sqrt hv.le
    have e4 : 4 / (d:ℝ) * s' t ^ 2 = 1 / 4 * (((g t)⁻¹ * g' t).trace ^ 2 / d) * vol (g t) := by
      rw [← e2]; simp only [s']; field_simp
    rw [e4]
    have : ((g t)⁻¹ * g' t).trace ^ 2 / d ≤ ((g t)⁻¹ * g' t * (g t)⁻¹ * g' t).trace := by
      rw [div_le_iff₀ hd']; linarith
    gcongr
  rw [intervalIntegral.integral_const_mul] at hmono
  have e0 : s 0 = Real.sqrt (vol g0) := by simp only [s, h0]
  have e1 : s 1 = Real.sqrt (vol g1) := by simp only [s, h1]
  rw [← e0, ← e1]
  calc 4 / (d:ℝ) * (s 0 - s 1) ^ 2 = 4 / d * (s 1 - s 0) ^ 2 := by ring
    _ ≤ 4 / d * ∫ t in (0:ℝ)..1, s' t ^ 2 := by gcongr
    _ ≤ _ := hmono

lemma vol_smul {d : ℕ} (hd : 1 ≤ d) {g : Matrix (Fin d) (Fin d) ℝ} (_ : g.PosDef) {w : ℝ} (hw : 0 < w) :
    vol ((w ^ (4 / (d:ℝ))) • g) = w ^ 2 * vol g := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold vol
  rw [Matrix.det_smul, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hw.le, div_mul_cancel₀ _ hd'.ne',
    Real.sqrt_mul (Real.rpow_nonneg hw.le _)]
  congr 1
  rw [show w ^ (4:ℝ) = (w ^ 2) ^ 2 by rw [← pow_mul]; exact_mod_cast Real.rpow_natCast w 4]
  exact Real.sqrt_sq (by positivity)

lemma exists_w {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) : ∃ w : ℝ, 0 < w ∧ c = w ^ (4 / (d:ℝ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨c ^ ((d:ℝ) / 4), by positivity, ?_⟩
  rw [← Real.rpow_mul hc.le, show (d:ℝ) / 4 * (4 / d) = 1 by field_simp, Real.rpow_one]

lemma attained {d : ℕ} (hd : 1 ≤ d) {g0 : Matrix (Fin d) (Fin d) ℝ} (hg : g0.PosDef) {w : ℝ} (hw : 0 < w) :
    ∃ g g' : ℝ → Matrix (Fin d) (Fin d) ℝ, IsPath g0 ((w ^ (4 / (d:ℝ))) • g0) g g' ∧
        energy g g' = 4 / d * (Real.sqrt (vol g0) - Real.sqrt (vol ((w ^ (4 / (d:ℝ))) • g0))) ^ 2 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  set a := 4 / (d:ℝ) with ha
  let l : ℝ → ℝ := fun t => 1 + t * (w - 1)
  have hl : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < l t := fun t ht => by
    have : l t = (1 - t) + t * w := by simp only [l]; ring
    rw [this]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have := mul_pos h hw; linarith [ht.2]
  have hld : ∀ t, HasDerivAt l (w - 1) t := fun t => by
    have := ((hasDerivAt_id t).mul_const (w - 1)).const_add 1
    rw [one_mul] at this; exact this
  have hlc : Continuous l := continuous_iff_continuousAt.2 fun t => (hld t).continuousAt
  let k' : ℝ → ℝ := fun t => (w - 1) * a * l t ^ (a - 1)
  have hkd : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun t => l t ^ a) (k' t) t := fun t ht =>
    (hld t).rpow_const (Or.inl (hl t ht).ne')
  refine ⟨fun t => (l t ^ a) • g0, fun t => k' t • g0, ⟨by simp [l], by simp [l], fun t ht => ⟨?_, ?_, fun i j => ⟨?_, ?_⟩⟩⟩, ?_⟩
  · exact hg.smul (Real.rpow_pos_of_pos (hl t ht) _)
  · have hs : g0ᵀ = g0 := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hg.1
    rw [Matrix.IsSymm, Matrix.transpose_smul, hs]
  · simpa using (hkd t ht).mul_const (g0 i j)
  · refine ContinuousAt.continuousWithinAt ?_
    simp only [Matrix.smul_apply, smul_eq_mul, k']
    exact (continuousAt_const.mul (hlc.continuousAt.rpow_const (Or.inl (hl t ht).ne'))).mul continuousAt_const
  · have hinv : g0⁻¹ * g0 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg.det_pos.ne')
    have hc : ∀ t ∈ Set.uIcc (0:ℝ) 1, 1 / 4 * (((l t ^ a) • g0)⁻¹ * (k' t • g0) * ((l t ^ a) • g0)⁻¹ * (k' t • g0)).trace *
        vol ((l t ^ a) • g0) = 4 / d * (w - 1) ^ 2 * vol g0 := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hlt := hl t ht
      have hk : 0 < l t ^ a := Real.rpow_pos_of_pos hlt _
      have e1 : ((l t ^ a) • g0)⁻¹ * (k' t • g0) = ((l t ^ a)⁻¹ * k' t) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        have hh : ((l t ^ a) • g0)⁻¹ = (l t ^ a)⁻¹ • g0⁻¹ := by
          apply Matrix.inv_eq_left_inv
          rw [Matrix.smul_mul, Matrix.mul_smul, hinv, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
        rw [hh, Matrix.smul_mul, Matrix.mul_smul, hinv, smul_smul]
      have e2 : (l t ^ a)⁻¹ * k' t = a * (w - 1) / l t := by
        simp only [k']; rw [Real.rpow_sub_one hlt.ne']; field_simp
      rw [Matrix.mul_assoc (((l t ^ a) • g0)⁻¹ * (k' t • g0)), e1, e2, vol_smul hd hg hlt]
      simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      rw [ha]; field_simp
    unfold energy
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, vol_smul hd hg hw,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hw.le]
    have := Real.sq_sqrt (vol_pos hg).le
    simp only [sub_zero, one_smul]
    calc 4 / (d:ℝ) * (w - 1) ^ 2 * vol g0 = 4 / d * (w - 1) ^ 2 * Real.sqrt (vol g0) ^ 2 := by rw [this]
      _ = _ := by ring

/-- KL dominates squared Hellinger. -/
lemma kl {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ Real.log (x / y) * x + y - x := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ x = a ^ 2 := ⟨Real.sqrt x, Real.sqrt_pos.2 hx, (Real.sq_sqrt hx.le).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ y = b ^ 2 := ⟨Real.sqrt y, Real.sqrt_pos.2 hy, (Real.sq_sqrt hy.le).symm⟩
  rw [Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, ← div_pow, Real.log_pow]
  have h := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
  rw [inv_div] at h
  have h2 : (1 - b / a) * (2 * a ^ 2) ≤ Real.log (a / b) * (2 * a ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
  have h3 : (1 - b / a) * (2 * a ^ 2) = 2 * a ^ 2 - 2 * a * b := by field_simp
  push_cast; nlinarith

lemma static {d : ℕ} (hd : 1 ≤ d) {g0 : Matrix (Fin d) (Fin d) ℝ} (hg : g0.PosDef) {w : ℝ} (hw : 0 < w) :
    4 / d * (Real.sqrt (vol g0) - Real.sqrt (vol ((w ^ (4 / (d:ℝ))) • g0))) ^ 2 ≤ 2 * D g0 ((w ^ (4 / (d:ℝ))) • g0) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hv := vol_pos hg
  have hk : 0 < w ^ (4 / (d:ℝ)) := Real.rpow_pos_of_pos hw _
  have hinv : g0⁻¹ * g0 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg.det_pos.ne')
  have hh : ((w ^ (4 / (d:ℝ))) • g0)⁻¹ * g0 = (w ^ (4 / (d:ℝ)))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have : ((w ^ (4 / (d:ℝ))) • g0)⁻¹ = (w ^ (4 / (d:ℝ)))⁻¹ • g0⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, hinv, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    rw [this, Matrix.smul_mul, hinv]
  have hr : vol g0 / vol ((w ^ (4 / (d:ℝ))) • g0) = (w ^ 2)⁻¹ := by rw [vol_smul hd hg hw]; field_simp
  have hr2 : ((w ^ 2)⁻¹) ^ (2 / (d:ℝ)) = (w ^ (4 / (d:ℝ)))⁻¹ := by
    rw [Real.inv_rpow (by positivity)]; congr 1
    rw [show w ^ 2 = w ^ (2:ℝ) by exact_mod_cast (Real.rpow_natCast w 2).symm, ← Real.rpow_mul hw.le]; congr 1; ring
  have h1 := kl hv (vol_pos (hg.smul hk))
  have hD : D g0 ((w ^ (4 / (d:ℝ))) • g0) = 2 / d * (Real.log (vol g0 / vol ((w ^ (4 / (d:ℝ))) • g0)) * vol g0 +
      vol ((w ^ (4 / (d:ℝ))) • g0) - vol g0) := by
    unfold D
    rw [hh, hr, hr2, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; ring
  rw [hD]
  have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 4 / d by positivity)
  calc _ ≤ _ := this
    _ = _ := by ring

end EbinLink

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_27086_c2.main := by
  intro d hd g0 g1 h0 h1
  refine ⟨fun g g' hp => EbinLink.lower hd hp, ?_⟩
  rintro ⟨c, hc, rfl⟩
  obtain ⟨w, hw, rfl⟩ := EbinLink.exists_w hd hc
  refine ⟨EbinLink.attained hd h0 hw, EbinLink.static hd h0 hw, ?_⟩
  have h2 := EbinLink.static hd h1 (inv_pos.2 hw)
  have e : ((w⁻¹) ^ (4 / (d:ℝ))) • ((w ^ (4 / (d:ℝ))) • g0) = g0 := by
    rw [smul_smul, Real.inv_rpow hw.le, inv_mul_cancel₀ hc.ne', one_smul]
  rw [e] at h2
  calc _ = _ := by rw [← neg_sub, neg_sq]
    _ ≤ _ := h2
