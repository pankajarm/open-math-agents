import OMAStatements.S_mo_330921_c2

namespace OMA.S_mo_330921_c2_Proof

open OMA.S_mo_330921_c2

private lemma timelike {n : ℕ} (v : Hyp n) : ‖v.val.2‖ < v.val.1 := by
  have h := v.property
  nlinarith

private lemma hyp_arc_filling_all (n : ℕ) (x y z p : Hyp n) (hp : p ∈ arc x y)
    (a : Hyp n) (ha : a ∈ arc p z) : ∃ q ∈ arc y z, a ∈ arc q x := by
  obtain ⟨r, s, hr, hs, hp⟩ := hp
  obtain ⟨t, u, ht, hu, ha⟩ := ha
  let b := t * s
  have hb : 0 ≤ b := mul_nonneg ht hs
  let w := b • y.val + u • z.val
  have he : a.val = w + (t * r) • x.val := by
    rw [ha, hp, smul_add, smul_smul, smul_smul]
    dsimp [w, b]
    abel
  by_cases h : b = 0 ∧ u = 0
  · refine ⟨y, ⟨1, 0, by norm_num, by norm_num, by simp⟩, 0, t * r, le_rfl, mul_nonneg ht hr, ?_⟩
    simpa [w, h.1, h.2] using he
  have hlt : ‖w.2‖ < w.1 := by
    change ‖b • y.val.2 + u • z.val.2‖ < b * y.val.1 + u * z.val.1
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg hu]
    have hy := timelike y
    have hz := timelike z
    rcases hb.eq_or_lt with e | e
    · have eu : 0 < u := lt_of_le_of_ne hu (fun k => h ⟨e.symm, k.symm⟩)
      nlinarith
    · nlinarith
  let d := Real.sqrt (w.1 ^ 2 - ‖w.2‖ ^ 2)
  have hd2 : 0 < w.1 ^ 2 - ‖w.2‖ ^ 2 := by
    nlinarith [norm_nonneg w.2,
      mul_pos (sub_pos.mpr hlt) (show 0 < w.1 + ‖w.2‖ by linarith [norm_nonneg w.2])]
  have hd : 0 < d := Real.sqrt_pos.2 hd2
  have hds : d ^ 2 = w.1 ^ 2 - ‖w.2‖ ^ 2 := Real.sq_sqrt hd2.le
  let q : Hyp n := ⟨d⁻¹ • w, by
    change 0 < d⁻¹ * w.1 ∧ (d⁻¹ * w.1) ^ 2 - ‖d⁻¹ • w.2‖ ^ 2 = 1
    constructor
    · exact mul_pos (inv_pos.mpr hd) (lt_of_le_of_lt (norm_nonneg _) hlt)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
      field_simp
      nlinarith⟩
  refine ⟨q, ⟨d⁻¹ * b, d⁻¹ * u, mul_nonneg (inv_pos.mpr hd).le hb, mul_nonneg (inv_pos.mpr hd).le hu, ?_⟩,
    d, t * r, hd.le, mul_nonneg ht hr, ?_⟩
  · change d⁻¹ • (b • y.val + u • z.val) = _
    rw [smul_add, smul_smul, smul_smul]
  · change a.val = d • (d⁻¹ • w) + _
    simpa [smul_smul, hd.ne'] using he

private lemma mink_symm {n : ℕ} (u v : ℝ × Spatial n) : mink u v = mink v u := by
  simp only [mink, real_inner_comm]
  ring

private lemma mink_self_hyp {n : ℕ} (x : Hyp n) : mink x.val x.val = 1 := by
  simp only [mink, real_inner_self_eq_norm_sq]
  have h := x.property.2
  linarith

private lemma mink_add_left {n : ℕ} (u v w : ℝ × Spatial n) :
    mink (u + v) w = mink u w + mink v w := by
  simp only [mink, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

private lemma mink_add_right {n : ℕ} (u v w : ℝ × Spatial n) :
    mink u (v + w) = mink u v + mink u w := by
  rw [mink_symm, mink_add_left, mink_symm, mink_symm w]

private lemma mink_smul_left {n : ℕ} (c : ℝ) (u v : ℝ × Spatial n) :
    mink (c • u) v = c * mink u v := by
  simp only [mink, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]
  ring

private lemma mink_smul_right {n : ℕ} (c : ℝ) (u v : ℝ × Spatial n) :
    mink u (c • v) = c * mink u v := by
  rw [mink_symm, mink_smul_left, mink_symm]

private lemma mink_sub_left {n : ℕ} (u v w : ℝ × Spatial n) :
    mink (u - v) w = mink u w - mink v w := by
  rw [sub_eq_add_neg, mink_add_left, show -v = (-1 : ℝ) • v by simp, mink_smul_left]
  ring

private lemma mink_sub_right {n : ℕ} (u v w : ℝ × Spatial n) :
    mink u (v - w) = mink u v - mink u w := by
  rw [mink_symm, mink_sub_left, mink_symm, mink_symm w]

private lemma mink_ge_one {n : ℕ} (x y : Hyp n) : 1 ≤ mink x.val y.val := by
  have hx := x.property
  have hy := y.property
  have hcs : @inner ℝ _ _ x.val.2 y.val.2 ≤ ‖x.val.2‖ * ‖y.val.2‖ := real_inner_le_norm _ _
  have hsq : (1 + ‖x.val.2‖ * ‖y.val.2‖) ^ 2 ≤ (x.val.1 * y.val.1) ^ 2 := by
    have h1 : x.val.1 ^ 2 = 1 + ‖x.val.2‖ ^ 2 := by linarith
    have h2 : y.val.1 ^ 2 = 1 + ‖y.val.2‖ ^ 2 := by linarith
    have h3 : (x.val.1 * y.val.1) ^ 2 = (1 + ‖x.val.2‖ ^ 2) * (1 + ‖y.val.2‖ ^ 2) := by
      rw [mul_pow, h1, h2]
    nlinarith [sq_nonneg (‖x.val.2‖ - ‖y.val.2‖)]
  have hpos1 : 0 ≤ 1 + ‖x.val.2‖ * ‖y.val.2‖ := by positivity
  have hpos2 : 0 ≤ x.val.1 * y.val.1 := by nlinarith
  have hle : 1 + ‖x.val.2‖ * ‖y.val.2‖ ≤ x.val.1 * y.val.1 := by nlinarith
  simp only [mink]
  linarith

private lemma mink_eq_one_iff {n : ℕ} (x y : Hyp n) : mink x.val y.val = 1 ↔ x = y := by
  constructor
  · intro h
    have hx := x.property
    have hy := y.property
    have hcs : @inner ℝ _ _ x.val.2 y.val.2 ≤ ‖x.val.2‖ * ‖y.val.2‖ := real_inner_le_norm _ _
    have h1 : x.val.1 ^ 2 = 1 + ‖x.val.2‖ ^ 2 := by linarith
    have h2 : y.val.1 ^ 2 = 1 + ‖y.val.2‖ ^ 2 := by linarith
    have hpos : 0 ≤ 1 + ‖x.val.2‖ * ‖y.val.2‖ := by positivity
    have hpos2 : 0 ≤ x.val.1 * y.val.1 := by nlinarith
    have hle : 1 + ‖x.val.2‖ * ‖y.val.2‖ ≤ x.val.1 * y.val.1 := by
      have h3 : (x.val.1 * y.val.1) ^ 2 = (1 + ‖x.val.2‖ ^ 2) * (1 + ‖y.val.2‖ ^ 2) := by
        rw [mul_pow, h1, h2]
      nlinarith [sq_nonneg (‖x.val.2‖ - ‖y.val.2‖)]
    simp only [mink] at h
    have hxy_eq : x.val.1 * y.val.1 = 1 + ‖x.val.2‖ * ‖y.val.2‖ := by linarith
    have hinner_eq : @inner ℝ _ _ x.val.2 y.val.2 = ‖x.val.2‖ * ‖y.val.2‖ := by linarith
    have hnorm_eq : ‖x.val.2‖ = ‖y.val.2‖ := by
      have h3 : (x.val.1 * y.val.1) ^ 2 = (1 + ‖x.val.2‖ ^ 2) * (1 + ‖y.val.2‖ ^ 2) := by
        rw [mul_pow, h1, h2]
      have hsq0 : (‖x.val.2‖ - ‖y.val.2‖) ^ 2 = 0 := by nlinarith
      linarith [sq_eq_zero_iff.mp hsq0]
    have hdiff0 : ‖x.val.2 - y.val.2‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hinner_eq, hnorm_eq]
      ring
    have hv2 : x.val.2 = y.val.2 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
    have hv1 : x.val.1 = y.val.1 := by nlinarith
    exact Subtype.ext (Prod.ext hv1 hv2)
  · rintro rfl
    exact mink_self_hyp x

private lemma arcosh_lt_arcosh_iff {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.arcosh a < Real.arcosh b ↔ a < b := by
  have ha0 : 0 ≤ Real.arcosh a := Real.arcosh_nonneg ha
  have hb0 : 0 ≤ Real.arcosh b := Real.arcosh_nonneg hb
  constructor
  · intro h
    have h' : |Real.arcosh a| < |Real.arcosh b| := by
      rwa [abs_of_nonneg ha0, abs_of_nonneg hb0]
    have := Real.cosh_lt_cosh.mpr h'
    rwa [Real.cosh_arcosh ha, Real.cosh_arcosh hb] at this
  · intro h
    have h' : Real.cosh (Real.arcosh a) < Real.cosh (Real.arcosh b) := by
      rwa [Real.cosh_arcosh ha, Real.cosh_arcosh hb]
    have := Real.cosh_lt_cosh.mp h'
    simpa [abs_of_nonneg ha0, abs_of_nonneg hb0] using this

private lemma arcosh_le_arcosh_iff {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.arcosh a ≤ Real.arcosh b ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, arcosh_lt_arcosh_iff hb ha]

private lemma mink_neg_nonneg_of_perp {n : ℕ} (y : Hyp n) (w : ℝ × Spatial n)
    (hw : mink w y.val = 0) : 0 ≤ -mink w w := by
  have hy := y.property
  have hwy : w.1 * y.val.1 = @inner ℝ _ _ w.2 y.val.2 := by
    simp only [mink] at hw
    linarith
  have hcs : (@inner ℝ _ _ w.2 y.val.2) ^ 2 ≤ ‖w.2‖ ^ 2 * ‖y.val.2‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm w.2 y.val.2
    have h2 : (@inner ℝ _ _ w.2 y.val.2) ^ 2 = |@inner ℝ _ _ w.2 y.val.2| ^ 2 := (sq_abs _).symm
    rw [h2, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq : w.1 ^ 2 * y.val.1 ^ 2 ≤ ‖w.2‖ ^ 2 * (y.val.1 ^ 2 - 1) := by
    have h0 : w.1 ^ 2 * y.val.1 ^ 2 = (@inner ℝ _ _ w.2 y.val.2) ^ 2 := by
      rw [← mul_pow, hwy]
    have hy2 : ‖y.val.2‖ ^ 2 = y.val.1 ^ 2 - 1 := by linarith
    rw [h0, ← hy2]
    exact hcs
  have hypos : 0 < y.val.1 ^ 2 := sq_pos_of_pos hy.1
  simp only [mink, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖w.2‖]

private lemma mink_perp_eq_zero_iff {n : ℕ} (y : Hyp n) (w : ℝ × Spatial n)
    (hw : mink w y.val = 0) : mink w w = 0 ↔ w = 0 := by
  constructor
  · intro h0
    have hy := y.property
    have hwy : w.1 * y.val.1 = @inner ℝ _ _ w.2 y.val.2 := by
      simp only [mink] at hw
      linarith
    have hcs : (@inner ℝ _ _ w.2 y.val.2) ^ 2 ≤ ‖w.2‖ ^ 2 * ‖y.val.2‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm w.2 y.val.2
      have h2 : (@inner ℝ _ _ w.2 y.val.2) ^ 2 = |@inner ℝ _ _ w.2 y.val.2| ^ 2 := (sq_abs _).symm
      rw [h2, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq : w.1 ^ 2 * y.val.1 ^ 2 ≤ ‖w.2‖ ^ 2 * (y.val.1 ^ 2 - 1) := by
      have h0' : w.1 ^ 2 * y.val.1 ^ 2 = (@inner ℝ _ _ w.2 y.val.2) ^ 2 := by
        rw [← mul_pow, hwy]
      have hy2 : ‖y.val.2‖ ^ 2 = y.val.1 ^ 2 - 1 := by linarith
      rw [h0', ← hy2]
      exact hcs
    simp only [mink, real_inner_self_eq_norm_sq] at h0
    have hw2_sq : ‖w.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w.2‖]
    have hw2 : w.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw2_sq)
    have hw1 : w.1 = 0 := by nlinarith
    exact Prod.ext hw1 hw2
  · rintro rfl
    simp [mink]

private lemma mink_cs_perp {n : ℕ} (y : Hyp n) (u v : ℝ × Spatial n)
    (hu : mink u y.val = 0) (hv : mink v y.val = 0) :
    mink u v ^ 2 ≤ (-mink u u) * (-mink v v) := by
  have hq : ∀ t : ℝ, 0 ≤ (-mink u u) + 2 * t * (-mink u v) + t ^ 2 * (-mink v v) := by
    intro t
    have hperp : mink (u + t • v) y.val = 0 := by
      rw [mink_add_left, mink_smul_left, hu, hv]; ring
    have hnn := mink_neg_nonneg_of_perp y (u + t • v) hperp
    have hexp : -mink (u + t • v) (u + t • v) =
        (-mink u u) + 2 * t * (-mink u v) + t ^ 2 * (-mink v v) := by
      rw [mink_add_left, mink_add_right, mink_add_right, mink_smul_left, mink_smul_right,
        mink_smul_left, mink_smul_right, mink_symm v u]
      ring
    linarith
  have hu_nn : 0 ≤ -mink u u := mink_neg_nonneg_of_perp y u hu
  have hv_nn : 0 ≤ -mink v v := mink_neg_nonneg_of_perp y v hv
  by_cases hv0 : -mink v v = 0
  · have hvv : mink v v = 0 := by linarith
    have hvz : v = 0 := (mink_perp_eq_zero_iff y v hv).mp hvv
    subst hvz
    simp [mink]
  · have hv_pos : 0 < -mink v v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
    have hv_ne : mink v v ≠ 0 := by linarith
    have hmin := hq (-(-mink u v) / (-mink v v))
    have halg : (-mink u u) + 2 * (-(-mink u v) / (-mink v v)) * (-mink u v) +
        (-(-mink u v) / (-mink v v)) ^ 2 * (-mink v v) =
        ((-mink u u) * (-mink v v) - mink u v ^ 2) / (-mink v v) := by
      field_simp [hv_ne]
      ring
    rw [halg] at hmin
    have := (div_nonneg_iff.mp hmin).resolve_right (by intro h; linarith)
    linarith

private lemma hypDist_metric (n : ℕ) : HasMetricAxioms (hypDist (n := n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    exact Real.arcosh_nonneg (mink_ge_one x y)
  · intro x y
    constructor
    · intro h
      have h1 : mink x.val y.val = 1 := by
        have := congrArg Real.cosh h
        rw [hypDist, Real.cosh_arcosh (mink_ge_one x y), Real.cosh_zero] at this
        exact this
      exact (mink_eq_one_iff x y).mp h1
    · rintro rfl
      simp [hypDist, mink_self_hyp]
  · intro x y
    simp only [hypDist, mink_symm]
  · intro x y z
    have hxy := mink_ge_one x y
    have hyz := mink_ge_one y z
    have hxz := mink_ge_one x z
    have ha : 0 ≤ hypDist x y := Real.arcosh_nonneg hxy
    have hb : 0 ≤ hypDist y z := Real.arcosh_nonneg hyz
    have hc : 0 ≤ hypDist x z := Real.arcosh_nonneg hxz
    let u := x.val - (mink x.val y.val) • y.val
    let v := z.val - (mink y.val z.val) • y.val
    have hu : mink u y.val = 0 := by
      dsimp [u]
      rw [mink_sub_left, mink_smul_left, mink_self_hyp]; ring
    have hv : mink v y.val = 0 := by
      dsimp [v]
      rw [mink_sub_left, mink_smul_left, mink_self_hyp, mink_symm]; ring
    have huu : -mink u u = mink x.val y.val ^ 2 - 1 := by
      dsimp [u]
      rw [mink_sub_left, mink_sub_right, mink_sub_right, mink_smul_left, mink_smul_right,
        mink_smul_left, mink_smul_right, mink_self_hyp, mink_self_hyp, mink_symm y.val x.val]
      ring
    have hvv : -mink v v = mink y.val z.val ^ 2 - 1 := by
      dsimp [v]
      rw [mink_sub_left, mink_sub_right, mink_sub_right, mink_smul_left, mink_smul_right,
        mink_smul_left, mink_smul_right, mink_self_hyp, mink_self_hyp, mink_symm z.val y.val]
      ring
    have hxz_eq : mink x.val z.val = mink x.val y.val * mink y.val z.val + mink u v := by
      have hx_dec : x.val = (mink x.val y.val) • y.val + u := by dsimp [u]; abel
      have hz_dec : z.val = (mink y.val z.val) • y.val + v := by dsimp [v]; abel
      conv_lhs => rw [hx_dec, hz_dec]
      rw [mink_add_left, mink_add_right, mink_add_right, mink_smul_left, mink_smul_right,
        mink_smul_left, mink_smul_right, mink_self_hyp, hu, mink_symm y.val v, hv]
      ring
    have hcs := mink_cs_perp y u v hu hv
    rw [huu, hvv] at hcs
    have huv_le : mink u v ≤ Real.sqrt (mink x.val y.val ^ 2 - 1) * Real.sqrt (mink y.val z.val ^ 2 - 1) := by
      have hsq1 : 0 ≤ mink x.val y.val ^ 2 - 1 := by nlinarith
      have hsq2 : 0 ≤ mink y.val z.val ^ 2 - 1 := by nlinarith
      have hrhs_nn : 0 ≤ Real.sqrt (mink x.val y.val ^ 2 - 1) * Real.sqrt (mink y.val z.val ^ 2 - 1) :=
        by positivity
      have hrhs_sq : (Real.sqrt (mink x.val y.val ^ 2 - 1) * Real.sqrt (mink y.val z.val ^ 2 - 1)) ^ 2 =
          (mink x.val y.val ^ 2 - 1) * (mink y.val z.val ^ 2 - 1) := by
        rw [mul_pow, Real.sq_sqrt hsq1, Real.sq_sqrt hsq2]
      nlinarith
    have hcosh_le : Real.cosh (hypDist x z) ≤ Real.cosh (hypDist x y + hypDist y z) := by
      rw [Real.cosh_add, hypDist, hypDist, hypDist, Real.cosh_arcosh hxz, Real.cosh_arcosh hxy,
        Real.cosh_arcosh hyz, Real.sinh_arcosh hxy, Real.sinh_arcosh hyz, hxz_eq]
      linarith
    have h1 : 1 ≤ Real.cosh (hypDist x y + hypDist y z) := Real.one_le_cosh _
    have h2 := (arcosh_le_arcosh_iff hxz h1).mpr (by rw [hypDist, Real.cosh_arcosh hxz] at hcosh_le; exact hcosh_le)
    rw [Real.arcosh_cosh (add_nonneg ha hb)] at h2
    exact h2

private lemma arc_eq_metricArc_hyp {n : ℕ} (x y : Hyp n) :
    arc x y = metricArc hypDist x y := by
  ext p
  simp only [arc, metricArc, Set.mem_ofPred_eq]
  have hxp := mink_ge_one x p
  have hpy := mink_ge_one p y
  have hxy := mink_ge_one x y
  constructor
  · rintro ⟨r, s, hr, hs, hp⟩
    have hmink_xp : mink x.val p.val = r + s * mink x.val y.val := by
      rw [hp, mink_add_right, mink_smul_right, mink_smul_right, mink_self_hyp]; ring
    have hmink_py : mink p.val y.val = r * mink x.val y.val + s := by
      rw [hp, mink_add_left, mink_smul_left, mink_smul_left, mink_self_hyp]; ring
    have hmink_pp : r ^ 2 + 2 * r * s * mink x.val y.val + s ^ 2 = 1 := by
      have h1 := mink_self_hyp p
      rw [hp] at h1
      simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right,
        mink_self_hyp, mink_symm y.val x.val] at h1
      linarith
    have hsq_xy : 0 ≤ mink x.val y.val ^ 2 - 1 := by nlinarith
    have hsq_xp : mink x.val p.val ^ 2 - 1 = s ^ 2 * (mink x.val y.val ^ 2 - 1) := by
      rw [hmink_xp]; nlinarith
    have hsq_py : mink p.val y.val ^ 2 - 1 = r ^ 2 * (mink x.val y.val ^ 2 - 1) := by
      rw [hmink_py]; nlinarith
    have hsqrt_xp : Real.sqrt (mink x.val p.val ^ 2 - 1) = s * Real.sqrt (mink x.val y.val ^ 2 - 1) := by
      rw [hsq_xp, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
    have hsqrt_py : Real.sqrt (mink p.val y.val ^ 2 - 1) = r * Real.sqrt (mink x.val y.val ^ 2 - 1) := by
      rw [hsq_py, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
    have hcosh_eq : Real.cosh (hypDist x p + hypDist p y) = Real.cosh (hypDist x y) := by
      rw [Real.cosh_add, hypDist, hypDist, hypDist, Real.cosh_arcosh hxp, Real.cosh_arcosh hpy,
        Real.cosh_arcosh hxy, Real.sinh_arcosh hxp, Real.sinh_arcosh hpy, hsqrt_xp, hsqrt_py,
        hmink_xp, hmink_py]
      have hS2 : Real.sqrt (mink x.val y.val ^ 2 - 1) ^ 2 = mink x.val y.val ^ 2 - 1 :=
        Real.sq_sqrt hsq_xy
      nlinarith
    have hsum_nn : 0 ≤ hypDist x p + hypDist p y :=
      add_nonneg (Real.arcosh_nonneg hxp) (Real.arcosh_nonneg hpy)
    have hxy_nn : 0 ≤ hypDist x y := Real.arcosh_nonneg hxy
    have := congrArg Real.arcosh hcosh_eq
    rwa [Real.arcosh_cosh hsum_nn, Real.arcosh_cosh hxy_nn] at this
  · intro heq
    let u := x.val - (mink x.val p.val) • p.val
    let v := y.val - (mink p.val y.val) • p.val
    have hu : mink u p.val = 0 := by
      dsimp [u]; rw [mink_sub_left, mink_smul_left, mink_self_hyp]; ring
    have hv : mink v p.val = 0 := by
      dsimp [v]; rw [mink_sub_left, mink_smul_left, mink_self_hyp, mink_symm]; ring
    have huu : -mink u u = mink x.val p.val ^ 2 - 1 := by
      dsimp [u]
      rw [mink_sub_left, mink_sub_right, mink_sub_right, mink_smul_left, mink_smul_right,
        mink_smul_left, mink_smul_right, mink_self_hyp, mink_self_hyp, mink_symm p.val x.val]
      ring
    have hvv : -mink v v = mink p.val y.val ^ 2 - 1 := by
      dsimp [v]
      rw [mink_sub_left, mink_sub_right, mink_sub_right, mink_smul_left, mink_smul_right,
        mink_smul_left, mink_smul_right, mink_self_hyp, mink_self_hyp, mink_symm y.val p.val]
      ring
    have hxy_eq : mink x.val y.val = mink x.val p.val * mink p.val y.val + mink u v := by
      have hx_dec : x.val = (mink x.val p.val) • p.val + u := by dsimp [u]; abel
      have hy_dec : y.val = (mink p.val y.val) • p.val + v := by dsimp [v]; abel
      conv_lhs => rw [hx_dec, hy_dec]
      rw [mink_add_left, mink_add_right, mink_add_right, mink_smul_left, mink_smul_right,
        mink_smul_left, mink_smul_right, mink_self_hyp, hu, mink_symm p.val v, hv]
      ring
    have huv_eq : mink u v = Real.sqrt (mink x.val p.val ^ 2 - 1) * Real.sqrt (mink p.val y.val ^ 2 - 1) := by
      have hcosh := congrArg Real.cosh heq
      rw [Real.cosh_add, hypDist, hypDist, hypDist, Real.cosh_arcosh hxp, Real.cosh_arcosh hpy,
        Real.cosh_arcosh hxy, Real.sinh_arcosh hxp, Real.sinh_arcosh hpy, hxy_eq] at hcosh
      linarith
    by_cases hxp1 : mink x.val p.val = 1
    · have hpx : x = p := (mink_eq_one_iff x p).mp hxp1
      subst hpx
      exact ⟨1, 0, by norm_num, by norm_num, by simp⟩
    · by_cases hpy1 : mink p.val y.val = 1
      · have hpye : p = y := (mink_eq_one_iff p y).mp hpy1
        subst hpye
        exact ⟨0, 1, by norm_num, by norm_num, by simp⟩
      · have hsq1 : 0 < mink x.val p.val ^ 2 - 1 := by
          have : 1 < mink x.val p.val := lt_of_le_of_ne hxp (Ne.symm hxp1)
          nlinarith
        have hsq2 : 0 < mink p.val y.val ^ 2 - 1 := by
          have : 1 < mink p.val y.val := lt_of_le_of_ne hpy (Ne.symm hpy1)
          nlinarith
        let lam := Real.sqrt (mink p.val y.val ^ 2 - 1)
        let mu := Real.sqrt (mink x.val p.val ^ 2 - 1)
        have hlam : 0 < lam := Real.sqrt_pos.mpr hsq2
        have hmu : 0 < mu := Real.sqrt_pos.mpr hsq1
        have hcomb_perp : mink (lam • u + mu • v) p.val = 0 := by
          rw [mink_add_left, mink_smul_left, mink_smul_left, hu, hv]; ring
        have hcomb_zero : mink (lam • u + mu • v) (lam • u + mu • v) = 0 := by
          simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right, mink_symm v u]
          have h1 : lam ^ 2 = mink p.val y.val ^ 2 - 1 := Real.sq_sqrt hsq2.le
          have h2 : mu ^ 2 = mink x.val p.val ^ 2 - 1 := Real.sq_sqrt hsq1.le
          have h_uu : mink u u = -mu ^ 2 := by linarith
          have h_vv : mink v v = -lam ^ 2 := by linarith
          have h3 : mink u v = mu * lam := huv_eq
          rw [h_uu, h_vv, h3]
          ring
        have hzero : lam • u + mu • v = 0 := (mink_perp_eq_zero_iff p _ hcomb_perp).mp hcomb_zero
        let D := lam * mink x.val p.val + mu * mink p.val y.val
        have hD : 0 < D := by dsimp [D]; nlinarith
        have hlin : D • p.val = lam • x.val + mu • y.val := by
          have hsub : lam • x.val + mu • y.val - D • p.val = lam • u + mu • v := by
            dsimp [u, v, D]
            rw [smul_sub, smul_sub, smul_smul, smul_smul, add_smul]
            abel
          rw [hzero] at hsub
          exact (sub_eq_zero.mp hsub).symm
        refine ⟨lam / D, mu / D, div_nonneg hlam.le hD.le, div_nonneg hmu.le hD.le, ?_⟩
        rw [show lam / D = D⁻¹ * lam by ring, show mu / D = D⁻¹ * mu by ring,
          ← smul_smul, ← smul_smul, ← smul_add, ← hlin, smul_smul, inv_mul_cancel₀ hD.ne', one_smul]

private lemma sinh_geo_identity (L s t : ℝ) :
    Real.sinh ((1 - s) * L) * Real.sinh ((1 - t) * L) +
      (Real.sinh ((1 - s) * L) * Real.sinh (t * L) +
        Real.sinh ((1 - t) * L) * Real.sinh (s * L)) * Real.cosh L +
      Real.sinh (s * L) * Real.sinh (t * L) =
    Real.sinh L ^ 2 * Real.cosh ((t - s) * L) := by
  have h1 : Real.sinh ((1 - s) * L) = Real.sinh L * Real.cosh (s * L) - Real.cosh L * Real.sinh (s * L) := by
    rw [show (1 - s) * L = L - s * L by ring, Real.sinh_sub]
  have h2 : Real.sinh ((1 - t) * L) = Real.sinh L * Real.cosh (t * L) - Real.cosh L * Real.sinh (t * L) := by
    rw [show (1 - t) * L = L - t * L by ring, Real.sinh_sub]
  have h3 : Real.cosh ((t - s) * L) = Real.cosh (t * L) * Real.cosh (s * L) - Real.sinh (t * L) * Real.sinh (s * L) := by
    rw [show (t - s) * L = t * L - s * L by ring, Real.cosh_sub]
  have h4 := Real.cosh_sq_sub_sinh_sq L
  rw [h1, h2, h3]
  linear_combination -(Real.sinh (s * L) * Real.sinh (t * L)) * h4

private noncomputable def hypGeo {n : ℕ} (x y : Hyp n) (t : ℝ) : Hyp n :=
  if hypDist x y = 0 then x
  else
    let L := hypDist x y
    let a := Real.sinh ((1 - t) * L) / Real.sinh L
    let b := Real.sinh (t * L) / Real.sinh L
    let w := a • x.val + b • y.val
    if hpos : 0 < w.1 ∧ w.1 ^ 2 - ‖w.2‖ ^ 2 = 1 then ⟨w, hpos⟩ else x

private lemma hypGeo_spec {n : ℕ} (x y : Hyp n) :
    IsConstSpeedGeodesic hypDist x y (hypGeo x y) ∧
    (∀ γ', IsConstSpeedGeodesic hypDist x y γ' → ∀ t, 0 ≤ t → t ≤ 1 → γ' t = hypGeo x y t) ∧
    metricArc hypDist x y = hypGeo x y '' Set.Icc (0 : ℝ) 1 := by
  have hm := hypDist_metric n
  by_cases hL0 : hypDist x y = 0
  · have hxy : x = y := (hm.2.1 x y).mp hL0
    subst hxy
    have hgeo : hypGeo x x = fun _ => x := by
      ext t; simp [hypGeo, hL0]
    refine ⟨⟨by simp [hgeo], by simp [hgeo], fun s t _ _ _ _ => by simp [hgeo, hL0]⟩, ?_, ?_⟩
    · intro γ' hγ' t ht0 ht1
      have hd0 : hypDist x (γ' t) = 0 := by
        have := hγ'.2.2 0 t le_rfl (by norm_num) ht0 ht1
        simpa [hγ'.1, hL0] using this
      rw [hgeo]
      exact ((hm.2.1 x (γ' t)).mp hd0).symm
    · ext p
      simp only [metricArc, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc, hgeo]
      constructor
      · intro hp
        have h1 : 0 ≤ hypDist x p := hm.1 x p
        have h2 : 0 ≤ hypDist p x := hm.1 p x
        have h3 : hypDist x p = 0 := by linarith [hL0]
        exact ⟨0, ⟨le_rfl, by norm_num⟩, (hm.2.1 x p).mp h3⟩
      · rintro ⟨_, _, rfl⟩
        simp [hL0]
  · set L := hypDist x y
    have hL_pos : 0 < L := lt_of_le_of_ne (hm.1 x y) (Ne.symm hL0)
    have hsh_pos : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL_pos
    have hC : mink x.val y.val = Real.cosh L := (Real.cosh_arcosh (mink_ge_one x y)).symm
    have hmink_w : ∀ s t : ℝ,
        mink ((Real.sinh ((1 - s) * L) / Real.sinh L) • x.val + (Real.sinh (s * L) / Real.sinh L) • y.val)
             ((Real.sinh ((1 - t) * L) / Real.sinh L) • x.val + (Real.sinh (t * L) / Real.sinh L) • y.val) =
        Real.cosh ((t - s) * L) := by
      intro s t
      simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right,
        mink_self_hyp, mink_symm y.val x.val, hC]
      have hid := sinh_geo_identity L s t
      have hsh_ne : Real.sinh L ≠ 0 := hsh_pos.ne'
      field_simp [hsh_ne]
      ring_nf at hid ⊢
      linarith
    have hmem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        let w := (Real.sinh ((1 - t) * L) / Real.sinh L) • x.val +
          (Real.sinh (t * L) / Real.sinh L) • y.val
        0 < w.1 ∧ w.1 ^ 2 - ‖w.2‖ ^ 2 = 1 := by
      intro t ht0 ht1
      dsimp only
      constructor
      · have ha : 0 ≤ Real.sinh ((1 - t) * L) / Real.sinh L :=
          div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (by linarith) hL_pos.le)) hsh_pos.le
        have hb : 0 ≤ Real.sinh (t * L) / Real.sinh L :=
          div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ht0 hL_pos.le)) hsh_pos.le
        change 0 < (Real.sinh ((1 - t) * L) / Real.sinh L) * x.val.1 +
          (Real.sinh (t * L) / Real.sinh L) * y.val.1
        by_cases ht : t = 0
        · subst ht
          simp only [sub_zero, one_mul, zero_mul, Real.sinh_zero, zero_div, add_zero,
            div_self hsh_pos.ne']
          exact x.property.1
        · have hb_pos : 0 < Real.sinh (t * L) / Real.sinh L :=
            div_pos (Real.sinh_pos_iff.mpr (mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) hL_pos)) hsh_pos
          nlinarith [x.property.1, y.property.1]
      · have hm1 := hmink_w t t
        simp only [sub_self, zero_mul, Real.cosh_zero, mink, real_inner_self_eq_norm_sq] at hm1
        linarith
    have hval : ∀ t, 0 ≤ t → t ≤ 1 →
        (hypGeo x y t).val = (Real.sinh ((1 - t) * L) / Real.sinh L) • x.val +
          (Real.sinh (t * L) / Real.sinh L) • y.val := by
      intro t ht0 ht1
      unfold hypGeo
      rw [if_neg hL0]
      exact congrArg Subtype.val (dif_pos (hmem t ht0 ht1))
    have hgeod : IsConstSpeedGeodesic hypDist x y (hypGeo x y) := by
      refine ⟨?_, ?_, ?_⟩
      · apply Subtype.ext
        rw [hval 0 le_rfl (by norm_num)]
        simp [div_self hsh_pos.ne']
      · apply Subtype.ext
        rw [hval 1 (by norm_num) le_rfl]
        simp [div_self hsh_pos.ne']
      · intro s t hs0 hs1 ht0 ht1
        change Real.arcosh (mink (hypGeo x y s).val (hypGeo x y t).val) = |t - s| * L
        rw [hval s hs0 hs1, hval t ht0 ht1, hmink_w s t]
        have habs : Real.cosh ((t - s) * L) = Real.cosh (|t - s| * L) := by
          rcases le_or_gt 0 (t - s) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, neg_mul, Real.cosh_neg]
        rw [habs, Real.arcosh_cosh (mul_nonneg (abs_nonneg _) hL_pos.le)]
    have huniq_pt : ∀ (p : Hyp n) (t : ℝ), 0 ≤ t → t ≤ 1 →
        hypDist x p = t * L → hypDist p y = (1 - t) * L → p = hypGeo x y t := by
      intro p t ht0 ht1 hxp hpy
      have hparc : p ∈ arc x y := by
        rw [arc_eq_metricArc_hyp]
        change hypDist x p + hypDist p y = L
        linarith
      obtain ⟨r, s, hr, hs, hp⟩ := hparc
      have hmink_xp : mink x.val p.val = r + s * mink x.val y.val := by
        rw [hp, mink_add_right, mink_smul_right, mink_smul_right, mink_self_hyp]; ring
      have hmink_py : mink p.val y.val = r * mink x.val y.val + s := by
        rw [hp, mink_add_left, mink_smul_left, mink_smul_left, mink_self_hyp]; ring
      have hmink_pp : r ^ 2 + 2 * r * s * mink x.val y.val + s ^ 2 = 1 := by
        have h1 := mink_self_hyp p
        rw [hp] at h1
        simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right,
          mink_self_hyp, mink_symm y.val x.val] at h1
        linarith
      have hs_eq : s * Real.sinh L = Real.sinh (t * L) := by
        have h1 : Real.sinh (hypDist x p) = Real.sqrt (mink x.val p.val ^ 2 - 1) :=
          Real.sinh_arcosh (mink_ge_one x p)
        have h2 : Real.sinh L = Real.sqrt (mink x.val y.val ^ 2 - 1) :=
          Real.sinh_arcosh (mink_ge_one x y)
        have hsq : mink x.val p.val ^ 2 - 1 = s ^ 2 * (mink x.val y.val ^ 2 - 1) := by
          rw [hmink_xp]; nlinarith
        rw [hxp] at h1
        rw [h1, h2, hsq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
      have hr_eq : r * Real.sinh L = Real.sinh ((1 - t) * L) := by
        have h1 : Real.sinh (hypDist p y) = Real.sqrt (mink p.val y.val ^ 2 - 1) :=
          Real.sinh_arcosh (mink_ge_one p y)
        have h2 : Real.sinh L = Real.sqrt (mink x.val y.val ^ 2 - 1) :=
          Real.sinh_arcosh (mink_ge_one x y)
        have hsq : mink p.val y.val ^ 2 - 1 = r ^ 2 * (mink x.val y.val ^ 2 - 1) := by
          rw [hmink_py]; nlinarith
        rw [hpy] at h1
        rw [h1, h2, hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
      apply Subtype.ext
      rw [hp, hval t ht0 ht1]
      have hr' : r = Real.sinh ((1 - t) * L) / Real.sinh L := (eq_div_iff hsh_pos.ne').mpr hr_eq
      have hs' : s = Real.sinh (t * L) / Real.sinh L := (eq_div_iff hsh_pos.ne').mpr hs_eq
      rw [hr', hs']
    refine ⟨hgeod, ?_, ?_⟩
    · intro γ' hγ' t ht0 ht1
      have h1 : hypDist x (γ' t) = t * L := by
        have := hγ'.2.2 0 t le_rfl (by norm_num) ht0 ht1
        simpa [hγ'.1, abs_of_nonneg ht0] using this
      have h2 : hypDist (γ' t) y = (1 - t) * L := by
        have := hγ'.2.2 t 1 ht0 ht1 (by norm_num) le_rfl
        simpa [hγ'.2.1, abs_of_nonneg (sub_nonneg.mpr ht1)] using this
      exact huniq_pt (γ' t) t ht0 ht1 h1 h2
    · ext p
      constructor
      · intro hp
        change hypDist x p + hypDist p y = L at hp
        let t := hypDist x p / L
        have ht0 : 0 ≤ t := div_nonneg (hm.1 x p) hL_pos.le
        have ht1 : t ≤ 1 := (div_le_one hL_pos).mpr (by linarith [hm.1 p y])
        have hxp : hypDist x p = t * L := (div_mul_cancel₀ _ hL_pos.ne').symm
        have hpy : hypDist p y = (1 - t) * L := by linarith
        exact ⟨t, ⟨ht0, ht1⟩, (huniq_pt p t ht0 ht1 hxp hpy).symm⟩
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        change hypDist x (hypGeo x y t) + hypDist (hypGeo x y t) y = L
        have h1 := hgeod.2.2 0 t le_rfl (by norm_num) ht0 ht1
        have h2 := hgeod.2.2 t 1 ht0 ht1 (by norm_num) le_rfl
        rw [hgeod.1, sub_zero, abs_of_nonneg ht0] at h1
        rw [hgeod.2.1, abs_of_nonneg (sub_nonneg.mpr ht1)] at h2
        linarith

private lemma euclid_mem_arc_iff {k : ℕ} (x y p : Spatial k) :
    ‖x - p‖ + ‖p - y‖ = ‖x - y‖ ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = (1 - t) • x + t • y := by
  constructor
  · intro h
    by_cases hxy : x = y
    · subst hxy
      have h0 : ‖x - p‖ = 0 := by
        have h1 := norm_nonneg (x - p)
        have h2 := norm_nonneg (p - x)
        simp only [sub_self, norm_zero] at h
        linarith
      have hxp : p = x := (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
      exact ⟨0, le_rfl, by norm_num, by simp [hxp]⟩
    · have hne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
      have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      let u := x - p
      let v := p - y
      have huv : u + v = x - y := by dsimp [u, v]; abel
      have hsum : ‖u‖ + ‖v‖ = ‖u + v‖ := by rwa [huv]
      have hinner : @inner ℝ _ _ u v = ‖u‖ * ‖v‖ := by
        have hsq := congrArg (fun a : ℝ => a ^ 2) hsum
        rw [norm_add_sq_real] at hsq
        nlinarith
      have hdiff0 : ‖‖v‖ • u - ‖u‖ • v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg v), abs_of_nonneg (norm_nonneg u),
          real_inner_smul_left, real_inner_smul_right, hinner]
        ring
      have hlin : ‖v‖ • u = ‖u‖ • v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
      have hp_eq : (‖u‖ + ‖v‖) • p = ‖v‖ • x + ‖u‖ • y := by
        dsimp [u, v] at hlin
        rw [smul_sub, smul_sub] at hlin
        rw [add_smul]
        have h1 : ‖v‖ • x + ‖u‖ • y = ‖u‖ • p + ‖v‖ • p := by
          calc ‖v‖ • x + ‖u‖ • y
              = (‖v‖ • x - ‖v‖ • p) + ‖v‖ • p + ‖u‖ • y := by abel
            _ = (‖u‖ • p - ‖u‖ • y) + ‖v‖ • p + ‖u‖ • y := by rw [hlin]
            _ = ‖u‖ • p + ‖v‖ • p := by abel
        exact h1.symm
      let t := ‖u‖ / ‖x - y‖
      have ht0 : 0 ≤ t := div_nonneg (norm_nonneg u) hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith [norm_nonneg v])
      have h1mt : 1 - t = ‖v‖ / ‖x - y‖ := by
        dsimp [t]
        field_simp [hne]
        linarith
      refine ⟨t, ht0, ht1, ?_⟩
      rw [h1mt]
      have hD : ‖u‖ + ‖v‖ = ‖x - y‖ := h
      rw [hD] at hp_eq
      calc p = ‖x - y‖⁻¹ • (‖x - y‖ • p) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = ‖x - y‖⁻¹ • (‖v‖ • x + ‖u‖ • y) := by rw [hp_eq]
        _ = (‖v‖ / ‖x - y‖) • x + (‖u‖ / ‖x - y‖) • y := by
            rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  · rintro ⟨t, ht0, ht1, rfl⟩
    have h1 : x - ((1 - t) • x + t • y) = t • (x - y) := by module
    have h2 : ((1 - t) • x + t • y) - y = (1 - t) • (x - y) := by module
    rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
    ring

private lemma euclid_triangle_filling (k : ℕ) :
    HasTriangleFilling (fun x y : Spatial k => ‖x - y‖) := by
  intro x y z p hp a ha
  change ‖x - p‖ + ‖p - y‖ = ‖x - y‖ at hp
  change ‖p - a‖ + ‖a - z‖ = ‖p - z‖ at ha
  rw [euclid_mem_arc_iff] at hp ha
  obtain ⟨s, hs0, hs1, rfl⟩ := hp
  obtain ⟨t, ht0, ht1, rfl⟩ := ha
  let w := (1 - t) * s + t
  by_cases hw : w = 0
  · have ht0' : t = 0 := by nlinarith
    have hs0' : s = 0 := by nlinarith
    refine ⟨y, ?_, ?_⟩
    · change ‖y - y‖ + ‖y - z‖ = ‖y - z‖; simp
    · change ‖y - ((1 - t) • ((1 - s) • x + s • y) + t • z)‖ +
        ‖((1 - t) • ((1 - s) • x + s • y) + t • z) - x‖ = ‖y - x‖
      simp [ht0', hs0']
  · have hw_pos : 0 < w := lt_of_le_of_ne (by dsimp [w]; nlinarith) (Ne.symm hw)
    have hw_le : w ≤ 1 := by dsimp [w]; nlinarith
    let u := t / w
    have hu0 : 0 ≤ u := div_nonneg ht0 hw_pos.le
    have hu1 : u ≤ 1 := (div_le_one hw_pos).mpr (by dsimp [w]; nlinarith)
    let q : Spatial k := (1 - u) • y + u • z
    refine ⟨q, ?_, ?_⟩
    · change ‖y - q‖ + ‖q - z‖ = ‖y - z‖
      rw [euclid_mem_arc_iff]
      exact ⟨u, hu0, hu1, rfl⟩
    · change ‖q - ((1 - t) • ((1 - s) • x + s • y) + t • z)‖ +
        ‖((1 - t) • ((1 - s) • x + s • y) + t • z) - x‖ = ‖q - x‖
      rw [euclid_mem_arc_iff]
      refine ⟨1 - w, by linarith, by linarith, ?_⟩
      have h1mu : w * (1 - u) = (1 - t) * s := by
        dsimp [u]; field_simp [hw]; dsimp [w]; ring
      have hwu : w * u = t := by
        dsimp [u]; field_simp [hw]
      have h1mw : 1 - w = (1 - t) * (1 - s) := by dsimp [w]; ring
      dsimp [q]
      rw [show 1 - (1 - w) = w by ring, smul_add, smul_add, smul_smul, smul_smul,
        smul_smul, smul_smul, h1mu, hwu, h1mw]
      module

private lemma sqrt_sum_sq_triangle {a₁ a₂ b₁ b₂ : ℝ} :
    Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  have h1 : 0 ≤ a₁ ^ 2 + b₁ ^ 2 := by positivity
  have h2 : 0 ≤ a₂ ^ 2 + b₂ ^ 2 := by positivity
  have h3 : 0 ≤ (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 := by positivity
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
    have hsq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
    have hrhs_sq : (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 =
        (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (a₁ ^ 2 + b₁ ^ 2)) (Real.sqrt_nonneg (a₂ ^ 2 + b₂ ^ 2))]
  have hsq_le : (Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2)) ^ 2 ≤
      (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt h3, add_sq (Real.sqrt _) (Real.sqrt _), Real.sq_sqrt h1, Real.sq_sqrt h2]
    linarith
  nlinarith [Real.sqrt_nonneg ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2),
    Real.sqrt_nonneg (a₁ ^ 2 + b₁ ^ 2), Real.sqrt_nonneg (a₂ ^ 2 + b₂ ^ 2)]

private lemma prodDist_metric (m k : ℕ) : HasMetricAxioms (prodDist (m := m) (k := k)) := by
  have hm := hypDist_metric m
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y; exact Real.sqrt_nonneg _
  · intro x y
    constructor
    · intro h
      have hsum : hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2 = 0 := by
        have hsq := congrArg (fun a : ℝ => a ^ 2) h
        simp only [prodDist] at hsq
        rw [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at hsq
        exact hsq
      have h1 : hypDist x.1 y.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖x.2 - y.2‖])
      have h2 : ‖x.2 - y.2‖ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (hypDist x.1 y.1)])
      exact Prod.ext ((hm.2.1 x.1 y.1).mp h1) (sub_eq_zero.mp (norm_eq_zero.mp h2))
    · rintro rfl
      simp [prodDist, (hm.2.1 _ _).mpr rfl]
  · intro x y
    simp only [prodDist, hm.2.2.1 x.1 y.1, norm_sub_rev x.2 y.2]
  · intro x y z
    have hH : hypDist x.1 z.1 ≤ hypDist x.1 y.1 + hypDist y.1 z.1 := hm.2.2.2 x.1 y.1 z.1
    have hE : ‖x.2 - z.2‖ ≤ ‖x.2 - y.2‖ + ‖y.2 - z.2‖ := by
      have : x.2 - z.2 = (x.2 - y.2) + (y.2 - z.2) := by abel
      rw [this]; exact norm_add_le _ _
    have hmono : prodDist x z ≤
        Real.sqrt ((hypDist x.1 y.1 + hypDist y.1 z.1) ^ 2 + (‖x.2 - y.2‖ + ‖y.2 - z.2‖) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have h1 : hypDist x.1 z.1 ^ 2 ≤ (hypDist x.1 y.1 + hypDist y.1 z.1) ^ 2 :=
        pow_le_pow_left₀ (hm.1 _ _) hH 2
      have h2 : ‖x.2 - z.2‖ ^ 2 ≤ (‖x.2 - y.2‖ + ‖y.2 - z.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hE 2
      linarith
    exact le_trans hmono sqrt_sum_sq_triangle

private lemma mem_prodArc_iff {m k : ℕ} (x y p : HypProd m k) :
    p ∈ metricArc prodDist x y ↔
      hypDist x.1 p.1 + hypDist p.1 y.1 = hypDist x.1 y.1 ∧
      ‖x.2 - p.2‖ + ‖p.2 - y.2‖ = ‖x.2 - y.2‖ ∧
      hypDist x.1 p.1 * ‖p.2 - y.2‖ = hypDist p.1 y.1 * ‖x.2 - p.2‖ := by
  have hm := hypDist_metric m
  set a₁ := hypDist x.1 p.1
  set a₂ := hypDist p.1 y.1
  set a := hypDist x.1 y.1
  set b₁ := ‖x.2 - p.2‖
  set b₂ := ‖p.2 - y.2‖
  set b := ‖x.2 - y.2‖
  have ha₁ : 0 ≤ a₁ := hm.1 _ _
  have ha₂ : 0 ≤ a₂ := hm.1 _ _
  have ha : 0 ≤ a := hm.1 _ _
  have hb₁ : 0 ≤ b₁ := norm_nonneg _
  have hb₂ : 0 ≤ b₂ := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hH : a ≤ a₁ + a₂ := hm.2.2.2 x.1 p.1 y.1
  have hE : b ≤ b₁ + b₂ := by
    have : x.2 - y.2 = (x.2 - p.2) + (p.2 - y.2) := by abel
    change ‖x.2 - y.2‖ ≤ _
    rw [this]; exact norm_add_le _ _
  constructor
  · intro heq
    change Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) at heq
    have hstep1 : Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hstep2 : Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤
        Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := sqrt_sum_sq_triangle
    have heq1 : Real.sqrt (a ^ 2 + b ^ 2) = Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) := by linarith
    have heq2 : Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) =
        Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by linarith
    have hsq1 : a ^ 2 + b ^ 2 = (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 := by
      have := congrArg (fun r : ℝ => r ^ 2) heq1
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at this
    have ha_eq : a₁ + a₂ = a := by nlinarith
    have hb_eq : b₁ + b₂ = b := by nlinarith
    have hsq2 := congrArg (fun r : ℝ => r ^ 2) heq2
    rw [Real.sq_sqrt (by positivity), add_sq (Real.sqrt _) (Real.sqrt _),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq2
    have hprod_eq : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) =
        a₁ * a₂ + b₁ * b₂ := by linarith
    have hsq3 := congrArg (fun r : ℝ => r ^ 2) hprod_eq
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq3
    have hcross0 : (a₁ * b₂ - a₂ * b₁) ^ 2 = 0 := by nlinarith
    exact ⟨ha_eq, hb_eq, sub_eq_zero.mp (sq_eq_zero_iff.mp hcross0)⟩
  · rintro ⟨ha_eq, hb_eq, hcross⟩
    change Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) = Real.sqrt (a ^ 2 + b ^ 2)
    have hprod : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) = a₁ * a₂ + b₁ * b₂ := by
      have hsq : (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 =
          (a₁ * a₂ + b₁ * b₂) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg (a₁ ^ 2 + b₁ ^ 2)) (Real.sqrt_nonneg (a₂ ^ 2 + b₂ ^ 2)),
        add_nonneg (mul_nonneg ha₁ ha₂) (mul_nonneg hb₁ hb₂)]
    have hsq_eq : (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 =
        (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), mul_assoc, hprod, ← ha_eq, ← hb_eq]
      ring
    nlinarith [Real.sqrt_nonneg (a₁ ^ 2 + b₁ ^ 2), Real.sqrt_nonneg (a₂ ^ 2 + b₂ ^ 2),
      Real.sqrt_nonneg (a ^ 2 + b ^ 2)]

private lemma prodDist_uniquelyGeodesic (m k : ℕ) :
    IsUniquelyGeodesic (prodDist (m := m) (k := k)) := by
  have hmH := hypDist_metric m
  have hmP := prodDist_metric m k
  intro x y
  obtain ⟨hH_geo, hH_uniq, hH_img⟩ := hypGeo_spec x.1 y.1
  let γ : ℝ → HypProd m k := fun t => (hypGeo x.1 y.1 t, (1 - t) • x.2 + t • y.2)
  have hγ_geo : IsConstSpeedGeodesic prodDist x y γ := by
    refine ⟨?_, ?_, ?_⟩
    · exact Prod.ext hH_geo.1 (by simp [γ])
    · exact Prod.ext hH_geo.2.1 (by simp [γ])
    · intro s t hs0 hs1 ht0 ht1
      change Real.sqrt (hypDist (hypGeo x.1 y.1 s) (hypGeo x.1 y.1 t) ^ 2 +
          ‖((1 - s) • x.2 + s • y.2) - ((1 - t) • x.2 + t • y.2)‖ ^ 2) =
        |t - s| * Real.sqrt (hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2)
      rw [hH_geo.2.2 s t hs0 hs1 ht0 ht1]
      have hdiff : ((1 - s) • x.2 + s • y.2) - ((1 - t) • x.2 + t • y.2) = (t - s) • (x.2 - y.2) := by
        module
      rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, ← mul_add,
        Real.sqrt_mul (sq_nonneg |t - s|), Real.sqrt_sq (abs_nonneg _)]
  have huniq_pt : ∀ (p : HypProd m k) (t : ℝ), 0 ≤ t → t ≤ 1 →
      hypDist x.1 p.1 = t * hypDist x.1 y.1 →
      hypDist p.1 y.1 = (1 - t) * hypDist x.1 y.1 →
      ‖x.2 - p.2‖ = t * ‖x.2 - y.2‖ →
      ‖p.2 - y.2‖ = (1 - t) * ‖x.2 - y.2‖ →
      p = γ t := by
    intro p t ht0 ht1 hH1 hH2 hE1 hE2
    apply Prod.ext
    · have hmem : p.1 ∈ metricArc hypDist x.1 y.1 := by
        change hypDist x.1 p.1 + hypDist p.1 y.1 = hypDist x.1 y.1; linarith
      rw [hH_img] at hmem
      obtain ⟨s, ⟨hs0, hs1⟩, hs_eq⟩ := hmem
      by_cases hL0 : hypDist x.1 y.1 = 0
      · have hx1y1 : x.1 = y.1 := (hmH.2.1 _ _).mp hL0
        have hp1 : x.1 = p.1 := (hmH.2.1 _ _).mp (by rw [hH1, hL0, mul_zero])
        have hgt : x.1 = hypGeo x.1 y.1 t := by
          have := hH_geo.2.2 0 t le_rfl (by norm_num) ht0 ht1
          rw [hH_geo.1, hL0, mul_zero] at this
          exact (hmH.2.1 _ _).mp this
        rw [← hp1, hgt]
      · have hs_dist : hypDist x.1 p.1 = s * hypDist x.1 y.1 := by
          have := hH_geo.2.2 0 s le_rfl (by norm_num) hs0 hs1
          rw [hH_geo.1, hs_eq, sub_zero, abs_of_nonneg hs0] at this
          exact this
        have hst : s = t := mul_right_cancel₀ hL0 (hs_dist.symm.trans hH1)
        rw [← hs_eq, hst]
    · have hmem : ‖x.2 - p.2‖ + ‖p.2 - y.2‖ = ‖x.2 - y.2‖ := by linarith
      obtain ⟨s, hs0, hs1, hs_eq⟩ := (euclid_mem_arc_iff x.2 y.2 p.2).mp hmem
      by_cases hD0 : ‖x.2 - y.2‖ = 0
      · have hx2y2 : x.2 = y.2 := sub_eq_zero.mp (norm_eq_zero.mp hD0)
        change p.2 = (1 - t) • x.2 + t • y.2
        rw [hs_eq, hx2y2]
        module
      · have hs_dist : ‖x.2 - p.2‖ = s * ‖x.2 - y.2‖ := by
          rw [hs_eq, show x.2 - ((1 - s) • x.2 + s • y.2) = s • (x.2 - y.2) by module,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        have hst : s = t := mul_right_cancel₀ hD0 (hs_dist.symm.trans hE1)
        rw [hs_eq, hst]
  refine ⟨γ, hγ_geo, ?_, ?_⟩
  · intro γ' hγ' t ht0 ht1
    have hmem : γ' t ∈ metricArc prodDist x y := by
      change prodDist x (γ' t) + prodDist (γ' t) y = prodDist x y
      have h1 := hγ'.2.2 0 t le_rfl (by norm_num) ht0 ht1
      have h2 := hγ'.2.2 t 1 ht0 ht1 (by norm_num) le_rfl
      rw [hγ'.1, sub_zero, abs_of_nonneg ht0] at h1
      rw [hγ'.2.1, abs_of_nonneg (sub_nonneg.mpr ht1)] at h2
      linarith
    obtain ⟨hHsum, hEsum, hcross⟩ := (mem_prodArc_iff x y (γ' t)).mp hmem
    have hdist1 : prodDist x (γ' t) = t * prodDist x y := by
      have := hγ'.2.2 0 t le_rfl (by norm_num) ht0 ht1
      rwa [hγ'.1, sub_zero, abs_of_nonneg ht0] at this
    have hsq : hypDist x.1 (γ' t).1 ^ 2 + ‖x.2 - (γ' t).2‖ ^ 2 =
        t ^ 2 * (hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2) := by
      have h := congrArg (fun a : ℝ => a ^ 2) hdist1
      simp only [prodDist] at h
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at h
      exact h
    have hcross' : hypDist x.1 (γ' t).1 * ‖x.2 - y.2‖ = hypDist x.1 y.1 * ‖x.2 - (γ' t).2‖ := by
      linear_combination hypDist x.1 (γ' t).1 * hEsum.symm + hcross - ‖x.2 - (γ' t).2‖ * hHsum.symm
    have hH1 : hypDist x.1 (γ' t).1 = t * hypDist x.1 y.1 := by
      by_cases hD : hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2 = 0
      · have hH0 : hypDist x.1 y.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖x.2 - y.2‖])
        have hE0 : ‖x.2 - y.2‖ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (hypDist x.1 y.1)])
        have h0 : hypDist x.1 (γ' t).1 = 0 := by nlinarith [hmH.1 x.1 (γ' t).1, hmH.1 (γ' t).1 y.1]
        rw [h0, hH0, mul_zero]
      · have hDpos : 0 < hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm hD)
        have hsqH : hypDist x.1 (γ' t).1 ^ 2 * (hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2) =
            (t * hypDist x.1 y.1) ^ 2 * (hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2) := by
          calc hypDist x.1 (γ' t).1 ^ 2 * (hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2)
              = hypDist x.1 (γ' t).1 ^ 2 * hypDist x.1 y.1 ^ 2 +
                  (hypDist x.1 (γ' t).1 * ‖x.2 - y.2‖) ^ 2 := by ring
            _ = hypDist x.1 (γ' t).1 ^ 2 * hypDist x.1 y.1 ^ 2 +
                  (hypDist x.1 y.1 * ‖x.2 - (γ' t).2‖) ^ 2 := by rw [hcross']
            _ = (hypDist x.1 (γ' t).1 ^ 2 + ‖x.2 - (γ' t).2‖ ^ 2) * hypDist x.1 y.1 ^ 2 := by ring
            _ = (t ^ 2 * (hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2)) * hypDist x.1 y.1 ^ 2 := by rw [hsq]
            _ = (t * hypDist x.1 y.1) ^ 2 * (hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2) := by ring
        have hsqH' : hypDist x.1 (γ' t).1 ^ 2 = (t * hypDist x.1 y.1) ^ 2 :=
          mul_right_cancel₀ hDpos.ne' hsqH
        nlinarith [hmH.1 x.1 (γ' t).1, mul_nonneg ht0 (hmH.1 x.1 y.1)]
    have hE1 : ‖x.2 - (γ' t).2‖ = t * ‖x.2 - y.2‖ := by
      have hsqE : ‖x.2 - (γ' t).2‖ ^ 2 = (t * ‖x.2 - y.2‖) ^ 2 := by
        rw [hH1] at hsq; nlinarith
      nlinarith [norm_nonneg (x.2 - (γ' t).2), mul_nonneg ht0 (norm_nonneg (x.2 - y.2))]
    exact huniq_pt (γ' t) t ht0 ht1 hH1 (by linarith) hE1 (by linarith)
  · ext p
    constructor
    · intro hp
      by_cases hD0 : prodDist x y = 0
      · have hxy : x = y := (hmP.2.1 _ _).mp hD0
        subst hxy
        change prodDist x p + prodDist p x = prodDist x x at hp
        rw [hD0] at hp
        have hxp : x = p := (hmP.2.1 _ _).mp (by linarith [hmP.1 x p, hmP.1 p x])
        exact ⟨0, ⟨le_rfl, by norm_num⟩, by rw [hγ_geo.1, hxp]⟩
      · have hDpos : 0 < prodDist x y := lt_of_le_of_ne (hmP.1 x y) (Ne.symm hD0)
        obtain ⟨hHsum, hEsum, hcross⟩ := (mem_prodArc_iff x y p).mp hp
        let t := prodDist x p / prodDist x y
        have ht0 : 0 ≤ t := div_nonneg (hmP.1 x p) hDpos.le
        have ht1 : t ≤ 1 := (div_le_one hDpos).mpr (by
          change prodDist x p + prodDist p y = prodDist x y at hp
          linarith [hmP.1 p y])
        have hsq : hypDist x.1 p.1 ^ 2 + ‖x.2 - p.2‖ ^ 2 =
            t ^ 2 * (hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2) := by
          have h1 : prodDist x p = t * prodDist x y := (div_mul_cancel₀ _ hD0).symm
          have h := congrArg (fun a : ℝ => a ^ 2) h1
          simp only [prodDist] at h
          rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at h
          exact h
        have hcross' : hypDist x.1 p.1 * ‖x.2 - y.2‖ = hypDist x.1 y.1 * ‖x.2 - p.2‖ := by
          linear_combination hypDist x.1 p.1 * hEsum.symm + hcross - ‖x.2 - p.2‖ * hHsum.symm
        have hsum_pos : 0 < hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2 := by
          by_contra h0
          have h0' : hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2 = 0 := by
            linarith [sq_nonneg (hypDist x.1 y.1), sq_nonneg ‖x.2 - y.2‖]
          apply hD0
          simp [prodDist, h0']
        have hH1 : hypDist x.1 p.1 = t * hypDist x.1 y.1 := by
          have hsqH : hypDist x.1 p.1 ^ 2 * (hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2) =
              (t * hypDist x.1 y.1) ^ 2 * (hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2) := by
            calc hypDist x.1 p.1 ^ 2 * (hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2)
                = hypDist x.1 p.1 ^ 2 * hypDist x.1 y.1 ^ 2 +
                    (hypDist x.1 p.1 * ‖x.2 - y.2‖) ^ 2 := by ring
              _ = hypDist x.1 p.1 ^ 2 * hypDist x.1 y.1 ^ 2 +
                    (hypDist x.1 y.1 * ‖x.2 - p.2‖) ^ 2 := by rw [hcross']
              _ = (hypDist x.1 p.1 ^ 2 + ‖x.2 - p.2‖ ^ 2) * hypDist x.1 y.1 ^ 2 := by ring
              _ = (t ^ 2 * (hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2)) * hypDist x.1 y.1 ^ 2 := by rw [hsq]
              _ = (t * hypDist x.1 y.1) ^ 2 * (hypDist x.1 y.1 ^ 2 + ‖x.2 - y.2‖ ^ 2) := by ring
          have hsqH' : hypDist x.1 p.1 ^ 2 = (t * hypDist x.1 y.1) ^ 2 :=
            mul_right_cancel₀ hsum_pos.ne' hsqH
          nlinarith [hmH.1 x.1 p.1, mul_nonneg ht0 (hmH.1 x.1 y.1)]
        have hE1 : ‖x.2 - p.2‖ = t * ‖x.2 - y.2‖ := by
          have hsqE : ‖x.2 - p.2‖ ^ 2 = (t * ‖x.2 - y.2‖) ^ 2 := by rw [hH1] at hsq; nlinarith
          nlinarith [norm_nonneg (x.2 - p.2), mul_nonneg ht0 (norm_nonneg (x.2 - y.2))]
        exact ⟨t, ⟨ht0, ht1⟩, (huniq_pt p t ht0 ht1 hH1 (by linarith) hE1 (by linarith)).symm⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      change prodDist x (γ t) + prodDist (γ t) y = prodDist x y
      have h1 := hγ_geo.2.2 0 t le_rfl (by norm_num) ht0 ht1
      have h2 := hγ_geo.2.2 t 1 ht0 ht1 (by norm_num) le_rfl
      rw [hγ_geo.1, sub_zero, abs_of_nonneg ht0] at h1
      rw [hγ_geo.2.1, abs_of_nonneg (sub_nonneg.mpr ht1)] at h2
      linarith

private lemma metricArc_symm {α : Type*} {d : α → α → ℝ} (hsym : ∀ x y, d x y = d y x)
    (x y : α) : metricArc d x y = metricArc d y x := by
  ext p
  simp only [metricArc, Set.mem_ofPred_eq, hsym x p, hsym p y, hsym x y, add_comm]

private lemma hasTriangleFilling_iff_fills_eq {α : Type*} {d : α → α → ℝ}
    (hsym : ∀ x y, d x y = d y x) :
    HasTriangleFilling d ↔
      ∀ x y z : α, triangleFill d z x y = triangleFill d x y z ∧
        triangleFill d x y z = triangleFill d y z x := by
  have hmem_fill : ∀ v x y a, a ∈ triangleFill d v x y ↔ ∃ p ∈ metricArc d x y, a ∈ metricArc d p v := by
    intro v x y a
    simp only [triangleFill, Set.mem_ofPred_eq, metricArc_symm hsym v]
  constructor
  · intro h x y z
    have hsub : ∀ u v w, triangleFill d w u v ⊆ triangleFill d u v w := by
      intro u v w a ha
      rw [hmem_fill] at ha ⊢
      obtain ⟨p, hp, ha⟩ := ha
      exact h u v w p hp a ha
    have h12 : triangleFill d z x y ⊆ triangleFill d x y z := hsub x y z
    have h23 : triangleFill d x y z ⊆ triangleFill d y z x := hsub y z x
    have h31 : triangleFill d y z x ⊆ triangleFill d z x y := hsub z x y
    exact ⟨Set.Subset.antisymm h12 (h23.trans h31), Set.Subset.antisymm h23 (h31.trans h12)⟩
  · intro h x y z p hp a ha
    have ha1 : a ∈ triangleFill d z x y := by
      rw [hmem_fill]; exact ⟨p, hp, ha⟩
    rw [(h x y z).1, hmem_fill] at ha1
    exact ha1

private lemma hyp1_dist_eq_abs (x y : Hyp 1) :
    hypDist x y = |Real.arsinh (x.val.2 0) - Real.arsinh (y.val.2 0)| := by
  set α := Real.arsinh (x.val.2 0)
  set β := Real.arsinh (y.val.2 0)
  have hx2 : x.val.2 0 = Real.sinh α := (Real.sinh_arsinh _).symm
  have hy2 : y.val.2 0 = Real.sinh β := (Real.sinh_arsinh _).symm
  have hxnorm : ‖x.val.2‖ ^ 2 = (x.val.2 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hynorm : ‖y.val.2‖ ^ 2 = (y.val.2 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hx1 : x.val.1 = Real.cosh α := by
    have hsq : x.val.1 ^ 2 = Real.cosh α ^ 2 := by
      have h1 := x.property.2
      have h2 := Real.cosh_sq_sub_sinh_sq α
      rw [hxnorm, hx2] at h1
      linarith
    nlinarith [x.property.1, Real.cosh_pos α]
  have hy1 : y.val.1 = Real.cosh β := by
    have hsq : y.val.1 ^ 2 = Real.cosh β ^ 2 := by
      have h1 := y.property.2
      have h2 := Real.cosh_sq_sub_sinh_sq β
      rw [hynorm, hy2] at h1
      linarith
    nlinarith [y.property.1, Real.cosh_pos β]
  have hinner : @inner ℝ _ _ x.val.2 y.val.2 = Real.sinh α * Real.sinh β := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, hx2, hy2, mul_comm]
  have hmink : mink x.val y.val = Real.cosh |α - β| := by
    simp only [mink, hx1, hy1, hinner]
    rw [← Real.cosh_sub]
    rcases le_or_gt 0 (α - β) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.cosh_neg]
  simp only [hypDist, hmink, Real.arcosh_cosh (abs_nonneg _)]

private lemma prod_filling_of_flat_or_hyp {m k : ℕ} (hmk : m ≤ 1 ∨ k = 0) :
    HasTriangleFilling (prodDist (m := m) (k := k)) := by
  rcases hmk with hm | rfl
  · interval_cases m
    · intro x y z p hp a ha
      have hH0 : ∀ u v : Hyp 0, hypDist u v = 0 := by
        intro u v
        have huv : u = v := by
          apply Subtype.ext
          apply Prod.ext
          · have hu := u.property
            have hv := v.property
            have hu2 : u.val.2 = 0 := Subsingleton.elim _ _
            have hv2 : v.val.2 = 0 := Subsingleton.elim _ _
            rw [hu2, norm_zero] at hu
            rw [hv2, norm_zero] at hv
            nlinarith
          · exact Subsingleton.elim _ _
        subst huv
        exact ((hypDist_metric 0).2.1 u u).mpr rfl
      have hdist : ∀ u v : HypProd 0 k, prodDist u v = ‖u.2 - v.2‖ := by
        intro u v
        simp [prodDist, hH0 u.1 v.1, Real.sqrt_sq (norm_nonneg _)]
      have hp' : ‖x.2 - p.2‖ + ‖p.2 - y.2‖ = ‖x.2 - y.2‖ := by
        change prodDist x p + prodDist p y = prodDist x y at hp
        simpa [hdist] using hp
      have ha' : ‖p.2 - a.2‖ + ‖a.2 - z.2‖ = ‖p.2 - z.2‖ := by
        change prodDist p a + prodDist a z = prodDist p z at ha
        simpa [hdist] using ha
      obtain ⟨q2, hq1, hq2⟩ := euclid_triangle_filling k x.2 y.2 z.2 p.2 hp' a.2 ha'
      refine ⟨(y.1, q2), ?_, ?_⟩
      · change prodDist y (y.1, q2) + prodDist (y.1, q2) z = prodDist y z
        simpa [metricArc, hdist] using hq1
      · change prodDist (y.1, q2) a + prodDist a x = prodDist (y.1, q2) x
        simpa [metricArc, hdist] using hq2
    · let iso : HypProd 1 k → Spatial (k + 1) := fun x =>
        (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm
          (Fin.cons (Real.arsinh (x.1.val.2 0)) (fun i => x.2 i))
      let isoInv : Spatial (k + 1) → HypProd 1 k := fun v =>
        let t := v 0
        let hpt : Hyp 1 := ⟨(Real.cosh t, (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => Real.sinh t)), by
          refine ⟨Real.cosh_pos t, ?_⟩
          rw [EuclideanSpace.norm_sq_eq]
          simp [Real.cosh_sq_sub_sinh_sq]⟩
        (hpt, (EuclideanSpace.equiv (Fin k) ℝ).symm (fun i => v i.succ))
      have hiso_dist : ∀ u v : HypProd 1 k, prodDist u v = ‖iso u - iso v‖ := by
        intro u v
        have hsq : ‖iso u - iso v‖ ^ 2 = hypDist u.1 v.1 ^ 2 + ‖u.2 - v.2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, hyp1_dist_eq_abs]
          have h0 : ‖(iso u - iso v) 0‖ ^ 2 = |Real.arsinh (u.1.val.2 0) - Real.arsinh (v.1.val.2 0)| ^ 2 := by
            simp [iso, Real.norm_eq_abs]
          have hs : ∀ i : Fin k, ‖(iso u - iso v) i.succ‖ ^ 2 = ‖(u.2 - v.2) i‖ ^ 2 := by
            intro i; simp [iso]
          rw [h0]
          simp_rw [hs]
        simp only [prodDist, ← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hiso_right : ∀ v : Spatial (k + 1), iso (isoInv v) = v := by
        intro v
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [iso, isoInv]
        · intro j; simp [iso, isoInv]
      intro x y z p hp a ha
      have hp' : ‖iso x - iso p‖ + ‖iso p - iso y‖ = ‖iso x - iso y‖ := by
        change prodDist x p + prodDist p y = prodDist x y at hp
        simpa [hiso_dist] using hp
      have ha' : ‖iso p - iso a‖ + ‖iso a - iso z‖ = ‖iso p - iso z‖ := by
        change prodDist p a + prodDist a z = prodDist p z at ha
        simpa [hiso_dist] using ha
      obtain ⟨q0, hq1, hq2⟩ := euclid_triangle_filling (k + 1) (iso x) (iso y) (iso z) (iso p) hp' (iso a) ha'
      refine ⟨isoInv q0, ?_, ?_⟩
      · change prodDist y (isoInv q0) + prodDist (isoInv q0) z = prodDist y z
        simpa [metricArc, hiso_dist, hiso_right] using hq1
      · change prodDist (isoInv q0) a + prodDist a x = prodDist (isoInv q0) x
        simpa [metricArc, hiso_dist, hiso_right] using hq2
  · intro x y z p hp a ha
    have hdist : ∀ u v : HypProd m 0, prodDist u v = hypDist u.1 v.1 := by
      intro u v
      have h0 : u.2 - v.2 = 0 := Subsingleton.elim _ _
      simp [prodDist, h0, Real.sqrt_sq ((hypDist_metric m).1 _ _)]
    have hp' : p.1 ∈ arc x.1 y.1 := by
      rw [arc_eq_metricArc_hyp]
      change prodDist x p + prodDist p y = prodDist x y at hp
      simpa [metricArc, hdist] using hp
    have ha' : a.1 ∈ arc p.1 z.1 := by
      rw [arc_eq_metricArc_hyp]
      change prodDist p a + prodDist a z = prodDist p z at ha
      simpa [metricArc, hdist] using ha
    obtain ⟨q1, hq1, hq2⟩ := hyp_arc_filling_all m x.1 y.1 z.1 p.1 hp' a.1 ha'
    rw [arc_eq_metricArc_hyp] at hq1 hq2
    refine ⟨(q1, 0), ?_, ?_⟩
    · change prodDist y (q1, 0) + prodDist (q1, 0) z = prodDist y z
      simpa [metricArc, hdist] using hq1
    · change prodDist (q1, 0) a + prodDist a x = prodDist (q1, 0) x
      simpa [metricArc, hdist] using hq2

private lemma cosh_two_mul_eq (t : ℝ) :
    Real.cosh (2 * t) = 2 * Real.cosh t ^ 2 - 1 := by
  rw [Real.cosh_two_mul]
  linear_combination -Real.cosh_sq_sub_sinh_sq t

private lemma cosh_three_mul (t : ℝ) :
    Real.cosh (3 * t) = 4 * Real.cosh t ^ 3 - 3 * Real.cosh t := by
  have h1 : 3 * t = 2 * t + t := by ring
  rw [h1, Real.cosh_add, Real.cosh_two_mul, Real.sinh_two_mul]
  have h2 := Real.cosh_sq_sub_sinh_sq t
  linear_combination -(3 * Real.cosh t) * h2

private lemma num_ineq1 :
    2 * (295 / Real.sqrt 45729) ^ 2 - 1 < 2131 / (3 * Real.sqrt 45729) := by
  have hW_pos : 0 < Real.sqrt 45729 := Real.sqrt_pos.mpr (by norm_num)
  have hW_sq : Real.sqrt 45729 ^ 2 = 45729 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hW_sq, lt_div_iff₀ (by positivity)]
  have hsq_lt : ((2 * (295 ^ 2 / 45729) - 1) * (3 * Real.sqrt 45729)) ^ 2 < 2131 ^ 2 := by
    rw [mul_pow, mul_pow, hW_sq]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt

private lemma num_ineq2 : 225 / Real.sqrt 45729 < (11 : ℝ) / 10 := by
  have hW_pos : 0 < Real.sqrt 45729 := Real.sqrt_pos.mpr (by norm_num)
  have hW_sq : Real.sqrt 45729 ^ 2 = 45729 := Real.sq_sqrt (by norm_num)
  rw [div_lt_iff₀ hW_pos]
  have hsq_lt : (225 : ℝ) ^ 2 < (11 / 10 * Real.sqrt 45729) ^ 2 := by
    rw [mul_pow, hW_sq]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

private lemma prod_counterexample {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ¬ HasTriangleFilling (prodDist (m := m) (k := k)) := by
  intro hfill
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let j0 : Fin k := ⟨0, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let e0 : Spatial m := (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i => if i = i0 then 1 else 0)
  let e1 : Spatial m := (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i => if i = i1 then 1 else 0)
  let f0 : Spatial k := (EuclideanSpace.equiv (Fin k) ℝ).symm (fun j => if j = j0 then 1 else 0)
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e0]
    nlinarith [norm_nonneg e0]
  have he1_norm : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e1]
    nlinarith [norm_nonneg e1]
  have hf0_norm : ‖f0‖ = 1 := by
    have hsq : ‖f0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [f0]
    nlinarith [norm_nonneg f0]
  have he01_inner : @inner ℝ _ _ e0 e1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases h : i = i0
    · subst h; simp [e0, e1, hi01]
    · simp [e0, e1, h]
  have he10_inner : @inner ℝ _ _ e1 e0 = 0 := by rw [real_inner_comm]; exact he01_inner
  let xH : Hyp m := ⟨(5 / 3, (-(4 / 3) : ℝ) • e0), by
    refine ⟨by norm_num, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, he0_norm]; norm_num⟩
  let yH : Hyp m := ⟨(5 / 3, (4 / 3 : ℝ) • e0), by
    refine ⟨by norm_num, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, he0_norm]; norm_num⟩
  let pH : Hyp m := ⟨(1, 0), by norm_num⟩
  let aH : Hyp m := ⟨(5 / 3, (4 / 3 : ℝ) • e1), by
    refine ⟨by norm_num, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, he1_norm]; norm_num⟩
  let zH : Hyp m := ⟨(41 / 9, (40 / 9 : ℝ) • e1), by
    refine ⟨by norm_num, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, he1_norm]; norm_num⟩
  let X : HypProd m k := (xH, 0)
  let Y : HypProd m k := (yH, 0)
  let Z : HypProd m k := (zH, f0)
  let P : HypProd m k := (pH, 0)
  let A : HypProd m k := (aH, (1 / 2 : ℝ) • f0)
  have hP_mem : P ∈ metricArc prodDist X Y := by
    rw [mem_prodArc_iff]
    refine ⟨?_, by simp [X, Y, P], by simp [X, Y, P]⟩
    change pH ∈ metricArc hypDist xH yH
    rw [← arc_eq_metricArc_hyp]
    refine ⟨3 / 10, 3 / 10, by norm_num, by norm_num, ?_⟩
    apply Prod.ext
    · change (1 : ℝ) = (3 / 10) * (5 / 3) + (3 / 10) * (5 / 3); norm_num
    · change (0 : Spatial m) = (3 / 10 : ℝ) • (-(4 / 3 : ℝ) • e0) + (3 / 10 : ℝ) • ((4 / 3 : ℝ) • e0)
      module
  have hA_mem : A ∈ metricArc prodDist P Z := by
    rw [mem_prodArc_iff]
    have haH_arc : hypDist pH aH + hypDist aH zH = hypDist pH zH := by
      change aH ∈ metricArc hypDist pH zH
      rw [← arc_eq_metricArc_hyp]
      refine ⟨3 / 10, 3 / 10, by norm_num, by norm_num, ?_⟩
      apply Prod.ext
      · change (5 / 3 : ℝ) = (3 / 10) * 1 + (3 / 10) * (41 / 9); norm_num
      · change (4 / 3 : ℝ) • e1 = (3 / 10 : ℝ) • (0 : Spatial m) + (3 / 10 : ℝ) • ((40 / 9 : ℝ) • e1)
        module
    have hmid_H : hypDist pH aH = hypDist aH zH := by
      simp only [hypDist]
      congr 1
      have h1 : mink pH.val aH.val = 5 / 3 := by simp [mink, pH, aH]
      have h2 : mink aH.val zH.val = 5 / 3 := by
        simp only [mink, aH, zH, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, he1_norm]
        norm_num
      rw [h1, h2]
    have hE1 : ‖(0 : Spatial k) - (1 / 2 : ℝ) • f0‖ = 1 / 2 := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, hf0_norm]; norm_num
    have hE2 : ‖(1 / 2 : ℝ) • f0 - f0‖ = 1 / 2 := by
      rw [show (1 / 2 : ℝ) • f0 - f0 = (-(1 / 2 : ℝ)) • f0 by module, norm_smul, Real.norm_eq_abs,
        hf0_norm]; norm_num
    have hE3 : ‖(0 : Spatial k) - f0‖ = 1 := by rw [zero_sub, norm_neg, hf0_norm]
    refine ⟨haH_arc, ?_, ?_⟩
    · change ‖(0 : Spatial k) - (1 / 2 : ℝ) • f0‖ + ‖(1 / 2 : ℝ) • f0 - f0‖ = ‖(0 : Spatial k) - f0‖
      rw [hE1, hE2, hE3]; norm_num
    · change hypDist pH aH * ‖(1 / 2 : ℝ) • f0 - f0‖ = hypDist aH zH * ‖(0 : Spatial k) - (1 / 2 : ℝ) • f0‖
      rw [hE1, hE2, hmid_H]
  obtain ⟨Q, hQ_mem, hA_mem2⟩ := hfill X Y Z P hP_mem A hA_mem
  obtain ⟨hq_H, hq_E, hq_prop⟩ := (mem_prodArc_iff Y Z Q).mp hQ_mem
  obtain ⟨ha_H, ha_E, ha_prop⟩ := (mem_prodArc_iff Q X A).mp hA_mem2
  have hq_arc : Q.1 ∈ arc yH zH := by rw [arc_eq_metricArc_hyp]; exact hq_H
  have ha_arc : aH ∈ arc Q.1 xH := by rw [arc_eq_metricArc_hyp]; exact ha_H
  obtain ⟨r₁, s₁, hr₁, hs₁, hq_eq⟩ := hq_arc
  obtain ⟨r₂, s₂, hr₂, hs₂, ha_eq⟩ := ha_arc
  have ha_comb : aH.val = (r₂ * r₁) • yH.val + (r₂ * s₁) • zH.val + s₂ • xH.val := by
    rw [ha_eq, hq_eq, smul_add, smul_smul, smul_smul]
  have hcoord_i0 : (0 : ℝ) = (r₂ * r₁) * (4 / 3) + s₂ * (-(4 / 3)) := by
    have h := congrArg (fun u : ℝ × Spatial m => u.2 i0) ha_comb
    simp [aH, yH, zH, xH, e0, e1, hi01] at h
    linarith
  have hcoord_i1 : (4 / 3 : ℝ) = (r₂ * s₁) * (40 / 9) := by
    have h := congrArg (fun u : ℝ × Spatial m => u.2 i1) ha_comb
    simp [aH, yH, zH, xH, e0, e1, hi01.symm] at h
    linarith
  have hcoord_0 : (5 / 3 : ℝ) = (r₂ * r₁) * (5 / 3) + (r₂ * s₁) * (41 / 9) + s₂ * (5 / 3) := by
    have h := congrArg Prod.fst ha_comb
    simp [aH, yH, zH, xH] at h
    linarith
  have hs2_eq : s₂ = r₂ * r₁ := by linarith
  have hr2s1 : r₂ * s₁ = 3 / 10 := by linarith
  have hr2r1 : r₂ * r₁ = 9 / 100 := by linarith
  have hr2_ne : r₂ ≠ 0 := by intro h0; rw [h0, zero_mul] at hr2s1; norm_num at hr2s1
  have hratio : 10 * r₁ = 3 * s₁ := by
    apply mul_left_cancel₀ hr2_ne
    linarith
  let W : ℝ := Real.sqrt 45729
  have hW_pos : 0 < W := Real.sqrt_pos.mpr (by norm_num)
  have hW_sq : W ^ 2 = 45729 := Real.sq_sqrt (by norm_num)
  have hq_scaled : Q.1.val = (s₁ / 90) • (455, (36 : ℝ) • e0 + (400 : ℝ) • e1) := by
    rw [hq_eq]
    have hr1_eq : r₁ = 3 / 10 * s₁ := by linarith
    rw [hr1_eq]
    apply Prod.ext
    · change (3 / 10 * s₁) * (5 / 3) + s₁ * (41 / 9) = (s₁ / 90) * 455
      ring
    · change (3 / 10 * s₁) • ((4 / 3 : ℝ) • e0) + s₁ • ((40 / 9 : ℝ) • e1) =
        (s₁ / 90) • ((36 : ℝ) • e0 + (400 : ℝ) • e1)
      module
  have hs1_eq : s₁ / 90 = W⁻¹ := by
    have hnorm_w : mink (455, (36 : ℝ) • e0 + (400 : ℝ) • e1)
        (455, (36 : ℝ) • e0 + (400 : ℝ) • e1) = 45729 := by
      simp only [mink, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, he0_norm, he1_norm, he01_inner,
        he10_inner]
      norm_num
    have h1 := mink_self_hyp Q.1
    rw [hq_scaled, mink_smul_left, mink_smul_right, hnorm_w] at h1
    have hs1_pos : 0 < s₁ / 90 := by
      have hfst := Q.1.property.1
      rw [hq_scaled] at hfst
      change 0 < (s₁ / 90) * 455 at hfst
      linarith
    have hsq : (s₁ / 90 * W) ^ 2 = 1 := by
      rw [mul_pow, hW_sq]; linarith
    have hprod1 : s₁ / 90 * W = 1 := by nlinarith
    exact eq_inv_of_mul_eq_one_left hprod1
  have hq_exact : Q.1.val = W⁻¹ • (455, (36 : ℝ) • e0 + (400 : ℝ) • e1) := by
    rw [hq_scaled, hs1_eq]
  have hmyq : mink yH.val Q.1.val = 2131 / (3 * W) := by
    rw [hq_exact, mink_smul_right]
    have h0 : mink yH.val (455, (36 : ℝ) • e0 + (400 : ℝ) • e1) = 2131 / 3 := by
      simp only [mink, yH, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he0_norm, he01_inner]
      norm_num
    rw [h0]; ring
  have hmqz : mink Q.1.val zH.val = 295 / W := by
    rw [hq_exact, mink_smul_left]
    have h0 : mink (455, (36 : ℝ) • e0 + (400 : ℝ) • e1) zH.val = 295 := by
      simp only [mink, zH, inner_add_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he1_norm, he01_inner]
      norm_num
    rw [h0]; ring
  have hmxa : mink xH.val aH.val = 25 / 9 := by
    simp only [mink, xH, aH, real_inner_smul_left, real_inner_smul_right, he01_inner]
    norm_num
  have hmaq : mink aH.val Q.1.val = 225 / W := by
    rw [hq_exact, mink_smul_right]
    have h0 : mink aH.val (455, (36 : ℝ) • e0 + (400 : ℝ) • e1) = 225 := by
      simp only [mink, aH, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he1_norm, he10_inner]
      norm_num
    rw [h0]; ring
  have hq_E' : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Q.2 = t • f0 := by
    change ‖(0 : Spatial k) - Q.2‖ + ‖Q.2 - f0‖ = ‖(0 : Spatial k) - f0‖ at hq_E
    obtain ⟨t, ht0, ht1, ht_eq⟩ := (euclid_mem_arc_iff (0 : Spatial k) f0 Q.2).mp hq_E
    exact ⟨t, ht0, ht1, by simpa using ht_eq⟩
  obtain ⟨t, ht0, ht1, hQ2⟩ := hq_E'
  have hEq1 : ‖(0 : Spatial k) - Q.2‖ = t := by
    rw [hQ2, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, hf0_norm, mul_one]
  have hEq2 : ‖Q.2 - f0‖ = 1 - t := by
    rw [hQ2, show t • f0 - f0 = (-(1 - t)) • f0 by module, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (sub_nonneg.mpr ht1), hf0_norm, mul_one]
  have ht_eq1 : t * hypDist yH zH = hypDist yH Q.1 := by
    change hypDist yH Q.1 * ‖Q.2 - f0‖ = hypDist Q.1 zH * ‖(0 : Spatial k) - Q.2‖ at hq_prop
    rw [hEq1, hEq2] at hq_prop
    have hq_H' : hypDist yH Q.1 + hypDist Q.1 zH = hypDist yH zH := hq_H
    linear_combination hq_prop.symm + t * hq_H'.symm
  have hEa1 : ‖Q.2 - (1 / 2 : ℝ) • f0‖ = |t - 1 / 2| := by
    rw [hQ2, show t • f0 - (1 / 2 : ℝ) • f0 = (t - 1 / 2) • f0 by module,
      norm_smul, Real.norm_eq_abs, hf0_norm, mul_one]
  have hEa2 : ‖(1 / 2 : ℝ) • f0 - (0 : Spatial k)‖ = 1 / 2 := by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, hf0_norm]; norm_num
  have hEa3 : ‖Q.2 - (0 : Spatial k)‖ = t := by
    rw [hQ2, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, hf0_norm, mul_one]
  have ht_ge_half : 1 / 2 ≤ t := by
    change ‖Q.2 - (1 / 2 : ℝ) • f0‖ + ‖(1 / 2 : ℝ) • f0 - (0 : Spatial k)‖ =
      ‖Q.2 - (0 : Spatial k)‖ at ha_E
    rw [hEa1, hEa2, hEa3] at ha_E
    linarith [neg_le_abs (t - 1 / 2)]
  have ht_eq2 : 2 * t * hypDist xH aH = hypDist xH Q.1 := by
    change hypDist Q.1 aH * ‖(1 / 2 : ℝ) • f0 - (0 : Spatial k)‖ =
      hypDist aH xH * ‖Q.2 - (1 / 2 : ℝ) • f0‖ at ha_prop
    rw [hEa1, hEa2, abs_of_nonneg (sub_nonneg.mpr ht_ge_half)] at ha_prop
    have hsym := (hypDist_metric m).2.2.1
    rw [hsym Q.1 aH, hsym aH xH] at ha_prop
    have ha_H' : hypDist xH aH + hypDist aH Q.1 = hypDist xH Q.1 := by
      change hypDist Q.1 aH + hypDist aH xH = hypDist Q.1 xH at ha_H
      rw [hsym Q.1 aH, hsym aH xH, hsym Q.1 xH] at ha_H
      linarith
    linarith
  have hkey_eq : 2 * hypDist yH Q.1 * hypDist xH aH = hypDist yH zH * hypDist xH Q.1 := by
    have h1 : 2 * (t * hypDist yH zH) * hypDist xH aH = hypDist yH zH * (2 * t * hypDist xH aH) := by ring
    rw [ht_eq1, ht_eq2] at h1
    exact h1
  have hineq1 : 2 * hypDist Q.1 zH < hypDist yH Q.1 := by
    have hcosh_lt : Real.cosh (2 * hypDist Q.1 zH) < Real.cosh (hypDist yH Q.1) := by
      rw [cosh_two_mul_eq, hypDist, hypDist, Real.cosh_arcosh (mink_ge_one Q.1 zH),
        Real.cosh_arcosh (mink_ge_one yH Q.1), hmyq, hmqz]
      exact num_ineq1
    have h1 := Real.cosh_lt_cosh.mp hcosh_lt
    have ha0 : 0 ≤ 2 * hypDist Q.1 zH := mul_nonneg (by norm_num) ((hypDist_metric m).1 _ _)
    have hb0 : 0 ≤ hypDist yH Q.1 := (hypDist_metric m).1 _ _
    rw [abs_of_nonneg ha0, abs_of_nonneg hb0] at h1
    exact h1
  have hineq2 : 3 * hypDist aH Q.1 < hypDist xH aH := by
    have hcosh_lt : Real.cosh (3 * hypDist aH Q.1) < Real.cosh (hypDist xH aH) := by
      rw [cosh_three_mul, hypDist, hypDist, Real.cosh_arcosh (mink_ge_one aH Q.1),
        Real.cosh_arcosh (mink_ge_one xH aH), hmxa]
      have hu_ge : 1 ≤ mink aH.val Q.1.val := mink_ge_one aH Q.1
      have hu_lt : mink aH.val Q.1.val < 11 / 10 := hmaq ▸ num_ineq2
      have hmono : 4 * mink aH.val Q.1.val ^ 3 - 3 * mink aH.val Q.1.val <
          4 * (11 / 10 : ℝ) ^ 3 - 3 * (11 / 10) := by
        set u := mink aH.val Q.1.val
        have hfac : (4 * (11 / 10 : ℝ) ^ 3 - 3 * (11 / 10)) - (4 * u ^ 3 - 3 * u) =
            (11 / 10 - u) * (4 * (u ^ 2 + (11 / 10) * u + (11 / 10) ^ 2) - 3) := by ring
        have hpos1 : 0 < 11 / 10 - u := by linarith
        have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu_ge
        have hpos2 : 0 < 4 * (u ^ 2 + (11 / 10) * u + (11 / 10) ^ 2) - 3 := by linarith
        have hmul_pos := mul_pos hpos1 hpos2
        linarith
      linarith [show (4 * (11 / 10 : ℝ) ^ 3 - 3 * (11 / 10)) < 25 / 9 by norm_num]
    have h1 := Real.cosh_lt_cosh.mp hcosh_lt
    have ha0 : 0 ≤ 3 * hypDist aH Q.1 := mul_nonneg (by norm_num) ((hypDist_metric m).1 _ _)
    have hb0 : 0 ≤ hypDist xH aH := (hypDist_metric m).1 _ _
    rw [abs_of_nonneg ha0, abs_of_nonneg hb0] at h1
    exact h1
  have hbound1 : 2 * hypDist yH zH < 3 * hypDist yH Q.1 := by
    have hq_H' : hypDist yH Q.1 + hypDist Q.1 zH = hypDist yH zH := hq_H
    linarith only [hq_H', hineq1]
  have hbound2 : 3 * hypDist xH Q.1 < 4 * hypDist xH aH := by
    have hsym := (hypDist_metric m).2.2.1
    have ha_H' : hypDist xH aH + hypDist aH Q.1 = hypDist xH Q.1 := by
      change hypDist Q.1 aH + hypDist aH xH = hypDist Q.1 xH at ha_H
      rw [hsym Q.1 aH, hsym aH xH, hsym Q.1 xH] at ha_H
      linarith only [ha_H]
    linarith only [ha_H', hineq2]
  have hpos_yz : 0 < hypDist yH zH := by
    have hne : hypDist yH zH ≠ 0 := by
      intro h0
      have hyz : yH = zH := ((hypDist_metric m).2.1 yH zH).mp h0
      have hfst : (5 / 3 : ℝ) = 41 / 9 := congrArg (fun u : Hyp m => u.val.1) hyz
      norm_num at hfst
    exact lt_of_le_of_ne ((hypDist_metric m).1 _ _) (Ne.symm hne)
  have hpos_xq : 0 < hypDist xH Q.1 := by
    have hpos_xa : 0 < hypDist xH aH := by
      have hne : hypDist xH aH ≠ 0 := by
        intro h0
        have hxa : xH = aH := ((hypDist_metric m).2.1 xH aH).mp h0
        have h1 : mink xH.val aH.val = 1 := (mink_eq_one_iff xH aH).mpr hxa
        rw [hmxa] at h1
        norm_num at h1
      exact lt_of_le_of_ne ((hypDist_metric m).1 _ _) (Ne.symm hne)
    have hsym := (hypDist_metric m).2.2.1
    have ha_H' : hypDist xH aH + hypDist aH Q.1 = hypDist xH Q.1 := by
      change hypDist Q.1 aH + hypDist aH xH = hypDist Q.1 xH at ha_H
      rw [hsym Q.1 aH, hsym aH xH, hsym Q.1 xH] at ha_H
      linarith only [ha_H]
    linarith only [ha_H', hpos_xa, (hypDist_metric m).1 aH Q.1]
  have hprod_strict : 6 * (hypDist yH zH * hypDist xH Q.1) <
      12 * (hypDist yH Q.1 * hypDist xH aH) := by
    have h1 : 0 < 2 * hypDist yH zH := by linarith only [hpos_yz]
    have h2 : 0 < 3 * hypDist xH Q.1 := by linarith only [hpos_xq]
    have hmul := mul_lt_mul'' hbound1 hbound2 h1.le h2.le
    linarith only [hmul]
  linarith only [hkey_eq, hprod_strict]

private lemma constant_curvature_planes_filling {α : Type*} (d : α → α → ℝ)
    (hm : HasMetricAxioms d) (hcc : HasConstantCurvaturePlanes d) :
    HasTriangleFilling d ∧
    (∀ x y z : α,
      triangleFill d z x y = triangleFill d x y z ∧
      triangleFill d x y z = triangleFill d y z x) := by
  have hfill : HasTriangleFilling d := by
    intro x y z p hp a ha
    rcases hcc x y z with
      ⟨f, hf_iso, ⟨u, rfl⟩, ⟨v, rfl⟩, ⟨w, rfl⟩, hf_tg⟩ |
      ⟨c, f, hc, hf_iso, ⟨u, rfl⟩, ⟨v, rfl⟩, ⟨w, rfl⟩, hf_tg⟩
    · obtain ⟨p', rfl⟩ := hf_tg u v hp
      obtain ⟨a', rfl⟩ := hf_tg p' w ha
      have hp' : ‖u - p'‖ + ‖p' - v‖ = ‖u - v‖ := by
        change d (f u) (f p') + d (f p') (f v) = d (f u) (f v) at hp
        simpa [hf_iso] using hp
      have ha' : ‖p' - a'‖ + ‖a' - w‖ = ‖p' - w‖ := by
        change d (f p') (f a') + d (f a') (f w) = d (f p') (f w) at ha
        simpa [hf_iso] using ha
      obtain ⟨q', hq1, hq2⟩ := euclid_triangle_filling 2 u v w p' hp' a' ha'
      refine ⟨f q', ?_, ?_⟩
      · change d (f v) (f q') + d (f q') (f w) = d (f v) (f w)
        simpa [metricArc, hf_iso] using hq1
      · change d (f q') (f a') + d (f a') (f u) = d (f q') (f u)
        simpa [metricArc, hf_iso] using hq2
    · obtain ⟨p', rfl⟩ := hf_tg u v hp
      obtain ⟨a', rfl⟩ := hf_tg p' w ha
      have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc.ne'
      have hp' : p' ∈ arc u v := by
        rw [arc_eq_metricArc_hyp]
        change d (f u) (f p') + d (f p') (f v) = d (f u) (f v) at hp
        simp only [hf_iso, ← mul_add] at hp
        exact mul_left_cancel₀ hcinv hp
      have ha' : a' ∈ arc p' w := by
        rw [arc_eq_metricArc_hyp]
        change d (f p') (f a') + d (f a') (f w) = d (f p') (f w) at ha
        simp only [hf_iso, ← mul_add] at ha
        exact mul_left_cancel₀ hcinv ha
      obtain ⟨q', hq1, hq2⟩ := hyp_arc_filling_all 2 u v w p' hp' a' ha'
      rw [arc_eq_metricArc_hyp] at hq1 hq2
      refine ⟨f q', ?_, ?_⟩
      · change d (f v) (f q') + d (f q') (f w) = d (f v) (f w)
        simp only [hf_iso, ← mul_add]
        exact congrArg (c⁻¹ * ·) hq1
      · change d (f q') (f a') + d (f a') (f u) = d (f q') (f u)
        simp only [hf_iso, ← mul_add]
        exact congrArg (c⁻¹ * ·) hq2
  exact ⟨hfill, (hasTriangleFilling_iff_fills_eq hm.2.2.1).mp hfill⟩

private lemma second_fundamental_form_vanishes
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (II : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] V)
    (hsym : ∀ u w, II u w = II w u)
    (v₁ v₂ v₃ : Fin 2 → ℝ)
    (h12 : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    (h23 : v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0 ≠ 0)
    (h31 : v₃ 0 * v₁ 1 - v₃ 1 * v₁ 0 ≠ 0)
    (h1 : II v₁ v₁ = 0) (h2 : II v₂ v₂ = 0) (h3 : II v₃ v₃ = 0)
    (u w : Fin 2 → ℝ) : II u w = 0 := by
  let D := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
  have hD : D ≠ 0 := h12
  have hdecomp : ∀ x : Fin 2 → ℝ,
      x = ((x 0 * v₂ 1 - x 1 * v₂ 0) / D) • v₁ + ((v₁ 0 * x 1 - v₁ 1 * x 0) / D) • v₂ := by
    intro x
    ext i
    fin_cases i
    · change x 0 = ((x 0 * v₂ 1 - x 1 * v₂ 0) / D) * v₁ 0 + ((v₁ 0 * x 1 - v₁ 1 * x 0) / D) * v₂ 0
      field_simp [hD]; dsimp [D]; ring
    · change x 1 = ((x 0 * v₂ 1 - x 1 * v₂ 0) / D) * v₁ 1 + ((v₁ 0 * x 1 - v₁ 1 * x 0) / D) * v₂ 1
      field_simp [hD]; dsimp [D]; ring
  let a := (v₃ 0 * v₂ 1 - v₃ 1 * v₂ 0) / D
  let b := (v₁ 0 * v₃ 1 - v₁ 1 * v₃ 0) / D
  have hv3 : v₃ = a • v₁ + b • v₂ := hdecomp v₃
  have ha_ne : a ≠ 0 := div_ne_zero (by intro h; exact h23 (by linarith)) h12
  have hb_ne : b ≠ 0 := div_ne_zero (by intro h; exact h31 (by linarith)) h12
  have h12_zero : II v₁ v₂ = 0 := by
    have hexp : II v₃ v₃ = (2 * a * b) • II v₁ v₂ := by
      rw [hv3]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        h1, h2, hsym v₂ v₁, smul_zero, zero_add, add_zero, smul_smul, ← add_smul]
      congr 1; ring
    rw [h3] at hexp
    have hcoeff : (2 * a * b : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha_ne) hb_ne
    exact (smul_eq_zero.mp hexp.symm).resolve_left hcoeff
  rw [hdecomp u, hdecomp w]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    h1, h2, h12_zero, hsym v₂ v₁, smul_zero, add_zero]

end OMA.S_mo_330921_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_330921_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _ x y z p hp a ha
    exact OMA.S_mo_330921_c2_Proof.hyp_arc_filling_all n x y z p hp a ha
  · intro m k
    exact ⟨OMA.S_mo_330921_c2_Proof.hypDist_metric m,
      fun x y => OMA.S_mo_330921_c2_Proof.arc_eq_metricArc_hyp x y,
      OMA.S_mo_330921_c2_Proof.prodDist_metric m k,
      OMA.S_mo_330921_c2_Proof.prodDist_uniquelyGeodesic m k⟩
  · intro m k
    have hiff : OMA.S_mo_330921_c2.HasTriangleFilling (OMA.S_mo_330921_c2.prodDist (m := m) (k := k)) ↔
        (m ≤ 1 ∨ k = 0) := by
      constructor
      · intro h
        by_contra hnot
        push Not at hnot
        exact OMA.S_mo_330921_c2_Proof.prod_counterexample (by omega) (by omega) h
      · exact OMA.S_mo_330921_c2_Proof.prod_filling_of_flat_or_hyp
    exact ⟨hiff,
      (OMA.S_mo_330921_c2_Proof.hasTriangleFilling_iff_fills_eq
        (OMA.S_mo_330921_c2_Proof.prodDist_metric m k).2.2.1).symm.trans hiff⟩
  · refine ⟨?_, ?_⟩
    · intro α d hm hcc
      exact OMA.S_mo_330921_c2_Proof.constant_curvature_planes_filling d hm hcc
    · intro V _ _ II hsym v₁ v₂ v₃ h12 h23 h31 h1 h2 h3 u w
      exact OMA.S_mo_330921_c2_Proof.second_fundamental_form_vanishes II hsym v₁ v₂ v₃ h12 h23 h31 h1 h2 h3 u w
