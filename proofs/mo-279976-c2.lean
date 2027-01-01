import OMAStatements.S_mo_279976_c2
import Mathlib

namespace P279976
open OMA.S_mo_279976_c2 Real
open scoped ContDiff

/-- the explicit map -/
noncomputable def F (m : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 7) :=
  !₂[p.2,
    m / 2 * cos (2 / m * height p) * cos (2 * (p.1 / m)),
    m / 2 * cos (2 / m * height p) * sin (2 * (p.1 / m)),
    m / 2 * √(5/8) * sin (2 / m * height p) * cos (p.1 / m),
    m / 2 * √(5/8) * sin (2 / m * height p) * sin (p.1 / m),
    m / 2 * √(3/8) * sin (2 / m * height p) * cos (3 * (p.1 / m)),
    m / 2 * √(3/8) * sin (2 / m * height p) * sin (3 * (p.1 / m))]

lemma cd_height : ContDiff ℝ ∞ height := by unfold height; fun_prop

lemma cd_F (m : ℝ) : ContDiff ℝ ∞ (F m) := by
  have := cd_height
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [F] <;> fun_prop

lemma cd_surface : ContDiff ℝ ∞ surface := by
  have := cd_height
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [surface] <;> fun_prop

lemma comp_apply {n : ℕ} {G : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} (hG : ContDiff ℝ ∞ G)
    (p v : ℝ × ℝ) (i : Fin n) : (fderiv ℝ G p v) i = fderiv ℝ (fun q => G q i) p v := by
  have h1 : HasFDerivAt G (fderiv ℝ G p) p := (hG.differentiable (by simp) p).hasFDerivAt
  have h2 := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
    (x := G p)).comp p h1
  have h3 : fderiv ℝ (fun q => G q i) p = _ := h2.fderiv
  rw [h3]; rfl

/-- derivative of the height -/
noncomputable def dh (p v : ℝ × ℝ) : ℝ := cos p.1 * cos p.2 * v.1 - sin p.1 * sin p.2 * v.2

lemma has_height (p : ℝ × ℝ) : HasFDerivAt height
    ((cos p.1 * cos p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (sin p.1 * sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sin
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).cos
  refine (h1.mul h2).congr_fderiv ?_
  ext <;> simp <;> ring

lemma d_height (p v : ℝ × ℝ) : fderiv ℝ height p v = dh p v := by
  rw [(has_height p).fderiv]; simp [dh]

lemma d_cos (A c d : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q => A * cos (c * height q) * cos (d * q.1)) p v =
      -(A * c * sin (c * height p) * cos (d * p.1)) * dh p v
        - A * d * cos (c * height p) * sin (d * p.1) * v.1 := by
  have h1 := (((has_height p).const_mul c).cos.const_mul A).mul
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul d).cos)
  have h3 : fderiv ℝ (fun q => A * cos (c * height q) * cos (d * q.1)) p = _ := h1.fderiv
  rw [h3]; simp [dh]; ring

lemma d_cos' (A c d : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q => A * cos (c * height q) * sin (d * q.1)) p v =
      -(A * c * sin (c * height p) * sin (d * p.1)) * dh p v
        + A * d * cos (c * height p) * cos (d * p.1) * v.1 := by
  have h1 := (((has_height p).const_mul c).cos.const_mul A).mul
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul d).sin)
  have h3 : fderiv ℝ (fun q => A * cos (c * height q) * sin (d * q.1)) p = _ := h1.fderiv
  rw [h3]; simp [dh]; ring

lemma d_sin (A c d : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q => A * sin (c * height q) * cos (d * q.1)) p v =
      A * c * cos (c * height p) * cos (d * p.1) * dh p v
        - A * d * sin (c * height p) * sin (d * p.1) * v.1 := by
  have h1 := (((has_height p).const_mul c).sin.const_mul A).mul
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul d).cos)
  have h3 : fderiv ℝ (fun q => A * sin (c * height q) * cos (d * q.1)) p = _ := h1.fderiv
  rw [h3]; simp [dh]; ring

lemma d_sin' (A c d : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q => A * sin (c * height q) * sin (d * q.1)) p v =
      A * c * cos (c * height p) * sin (d * p.1) * dh p v
        + A * d * sin (c * height p) * cos (d * p.1) * v.1 := by
  have h1 := (((has_height p).const_mul c).sin.const_mul A).mul
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul d).sin)
  have h3 : fderiv ℝ (fun q => A * sin (c * height q) * sin (d * q.1)) p = _ := h1.fderiv
  rw [h3]; simp [dh]; ring

lemma d_fst (p v : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ => q.1) p v = v.1 := by
  rw [show fderiv ℝ (fun q : ℝ × ℝ => q.1) p = _ from (hasFDerivAt_fst (𝕜 := ℝ)).fderiv]; rfl
lemma d_snd (p v : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ => q.2) p v = v.2 := by
  rw [show fderiv ℝ (fun q : ℝ × ℝ => q.2) p = _ from (hasFDerivAt_snd (𝕜 := ℝ)).fderiv]; rfl

lemma pb_surface (p v w : ℝ × ℝ) :
    pullback surface p v w = v.1 * w.1 + v.2 * w.2 + dh p v * dh p w := by
  have e0 : ∀ v, (fderiv ℝ surface p v) 0 = v.1 := fun v => by
    rw [comp_apply cd_surface]; exact d_fst p v
  have e1 : ∀ v, (fderiv ℝ surface p v) 1 = v.2 := fun v => by
    rw [comp_apply cd_surface]; exact d_snd p v
  have e2 : ∀ v, (fderiv ℝ surface p v) 2 = dh p v := fun v => by
    rw [comp_apply cd_surface]; exact d_height p v
  simp only [pullback, PiLp.inner_apply, Fin.sum_univ_three, e0, e1, e2]
  simp; ring

lemma pb_F (m : ℝ) (hm : m ≠ 0) (p v w : ℝ × ℝ) :
    pullback (F m) p v w = v.1 * w.1 + v.2 * w.2 + dh p v * dh p w := by
  have e0 : ∀ v, (fderiv ℝ (F m) p v) 0 = v.2 := fun v => by
    rw [comp_apply (cd_F m)]; exact d_snd p v
  have e1 : ∀ v, (fderiv ℝ (F m) p v) 1 =
      fderiv ℝ (fun q => m / 2 * cos (2 / m * height q) * cos (2 / m * q.1)) p v := fun v => by
    rw [comp_apply (cd_F m)]
    congr 2; funext q; rw [show 2 / m * q.1 = 2 * (q.1 / m) by ring]; rfl
  have e2 : ∀ v, (fderiv ℝ (F m) p v) 2 =
      fderiv ℝ (fun q => m / 2 * cos (2 / m * height q) * sin (2 / m * q.1)) p v := fun v => by
    rw [comp_apply (cd_F m)]
    congr 2; funext q; rw [show 2 / m * q.1 = 2 * (q.1 / m) by ring]; rfl
  have e3 : ∀ v, (fderiv ℝ (F m) p v) 3 =
      fderiv ℝ (fun q => m / 2 * √(5/8) * sin (2 / m * height q) * cos (1 / m * q.1)) p v := fun v => by
    rw [comp_apply (cd_F m)]
    congr 2; funext q; rw [show 1 / m * q.1 = q.1 / m by ring]; rfl
  have e4 : ∀ v, (fderiv ℝ (F m) p v) 4 =
      fderiv ℝ (fun q => m / 2 * √(5/8) * sin (2 / m * height q) * sin (1 / m * q.1)) p v := fun v => by
    rw [comp_apply (cd_F m)]
    congr 2; funext q; rw [show 1 / m * q.1 = q.1 / m by ring]; rfl
  have e5 : ∀ v, (fderiv ℝ (F m) p v) 5 =
      fderiv ℝ (fun q => m / 2 * √(3/8) * sin (2 / m * height q) * cos (3 / m * q.1)) p v := fun v => by
    rw [comp_apply (cd_F m)]
    congr 2; funext q; rw [show 3 / m * q.1 = 3 * (q.1 / m) by ring]; rfl
  have e6 : ∀ v, (fderiv ℝ (F m) p v) 6 =
      fderiv ℝ (fun q => m / 2 * √(3/8) * sin (2 / m * height q) * sin (3 / m * q.1)) p v := fun v => by
    rw [comp_apply (cd_F m)]
    congr 2; funext q; rw [show 3 / m * q.1 = 3 * (q.1 / m) by ring]; rfl
  simp only [pullback, PiLp.inner_apply, Fin.sum_univ_seven, e0, e1, e2, e3, e4, e5, e6,
    d_cos, d_cos', d_sin, d_sin']
  simp only [RCLike.inner_apply, conj_trivial]
  have s5 : √(5/8 : ℝ) ^ 2 = 5/8 := Real.sq_sqrt (by norm_num)
  have s3 : √(3/8 : ℝ) ^ 2 = 3/8 := Real.sq_sqrt (by norm_num)
  have t0 := Real.sin_sq_add_cos_sq (2 / m * height p)
  have t1 := Real.sin_sq_add_cos_sq (1 / m * p.1)
  have t2 := Real.sin_sq_add_cos_sq (2 / m * p.1)
  have t3 := Real.sin_sq_add_cos_sq (3 / m * p.1)
  generalize sin (2 / m * height p) = S at *
  generalize cos (2 / m * height p) = C at *
  generalize sin (1 / m * p.1) = S1 at *
  generalize cos (1 / m * p.1) = C1 at *
  generalize sin (2 / m * p.1) = S2 at *
  generalize cos (2 / m * p.1) = C2 at *
  generalize sin (3 / m * p.1) = S3 at *
  generalize cos (3 / m * p.1) = C3 at *
  generalize √(5/8 : ℝ) = r5 at *
  generalize √(3/8 : ℝ) = r3 at *
  generalize dh p v = a at *
  generalize dh p w = b at *
  field_simp
  have E : S ^ 2 * (S2 ^ 2 + C2 ^ 2) + C ^ 2 * (r5 ^ 2 * (S1 ^ 2 + C1 ^ 2) + r3 ^ 2 * (S3 ^ 2 + C3 ^ 2)) = 1 := by
    rw [t1, t2, t3, s5, s3]; linarith
  have E' : 4 * C ^ 2 * (S2 ^ 2 + C2 ^ 2) + S ^ 2 * (r5 ^ 2 * (S1 ^ 2 + C1 ^ 2) + 9 * r3 ^ 2 * (S3 ^ 2 + C3 ^ 2)) = 4 := by
    rw [t1, t2, t3, s5, s3]; linarith
  linear_combination (4 * a * b) * E + v.1 * w.1 * E'

lemma height_shift (m : ℕ) (hm : Odd m) (p : ℝ × ℝ) :
    height (p + (m * π, 0)) = - height p := by
  simp [height, Real.sin_add_nat_mul_pi, hm.neg_one_pow]

lemma F_shift (m : ℕ) (hm : Odd m) (x y : ℝ) : F m (x + m * π, y) = F m (x, y) := by
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.pos.ne'
  have h := height_shift m hm (x, y)
  simp only [Prod.mk_add_mk, add_zero] at h
  have q : (x + m * π) / m = x / m + π := by field_simp
  have q2 : 2 * (x / m + π) = 2 * (x / m) + 2 * π := by ring
  have q3 : 3 * (x / m + π) = (3 * (x / m) + π) + 2 * π := by ring
  simp only [F, h, q, q2, q3, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_add_pi,
    Real.sin_add_pi, mul_neg, Real.cos_neg, Real.sin_neg, neg_mul, neg_neg]

lemma F_inj (m : ℕ) (hm : Odd m) (x y x' y' : ℝ) (h : F m (x, y) = F m (x', y')) :
    y = y' ∧ ∃ k : ℤ, x - x' = k * (m * π) := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.pos
  have h0 : (m : ℝ) ≠ 0 := by positivity
  have c0 := congrArg (fun z : EuclideanSpace ℝ (Fin 7) => z 0) h
  have c1 := congrArg (fun z : EuclideanSpace ℝ (Fin 7) => z 1) h
  have c2 := congrArg (fun z : EuclideanSpace ℝ (Fin 7) => z 2) h
  have c3 := congrArg (fun z : EuclideanSpace ℝ (Fin 7) => z 3) h
  have c4 := congrArg (fun z : EuclideanSpace ℝ (Fin 7) => z 4) h
  change y = y' at c0
  change (m:ℝ) / 2 * cos (2 / m * height (x,y)) * cos (2 * (x / m)) =
    m / 2 * cos (2 / m * height (x',y')) * cos (2 * (x' / m)) at c1
  change (m:ℝ) / 2 * cos (2 / m * height (x,y)) * sin (2 * (x / m)) =
    m / 2 * cos (2 / m * height (x',y')) * sin (2 * (x' / m)) at c2
  change (m:ℝ) / 2 * √(5/8) * sin (2 / m * height (x,y)) * cos (x / m) =
    m / 2 * √(5/8) * sin (2 / m * height (x',y')) * cos (x' / m) at c3
  change (m:ℝ) / 2 * √(5/8) * sin (2 / m * height (x,y)) * sin (x / m) =
    m / 2 * √(5/8) * sin (2 / m * height (x',y')) * sin (x' / m) at c4
  refine ⟨c0, ?_⟩
  have bd : ∀ q : ℝ × ℝ, |2 / m * height q| ≤ 2 := fun q => by
    rw [abs_mul, height, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 / m)]
    have a1 := Real.abs_sin_le_one q.1
    have a2 := Real.abs_cos_le_one q.2
    have a3 : (2 : ℝ) / m ≤ 2 := div_le_self (by norm_num) h1
    have a4 : |sin q.1| * |cos q.2| ≤ 1 := mul_le_one₀ a1 (abs_nonneg _) a2
    have : (0:ℝ) ≤ 2 / m := by positivity
    have := abs_nonneg (sin q.1); have := abs_nonneg (cos q.2)
    nlinarith [mul_nonneg ‹0 ≤ |sin q.1|› ‹0 ≤ |cos q.2|›]
  have b := bd (x, y)
  have b' := bd (x', y')
  generalize 2 / m * height (x, y) = s at *
  generalize 2 / m * height (x', y') = s' at *
  have r : (m : ℝ) / 2 * √(5/8) ≠ 0 := by positivity
  have r' : (m : ℝ) / 2 ≠ 0 := by positivity
  simp only [mul_assoc] at c1 c2
  rw [mul_assoc _ (sin s), mul_assoc _ (sin s')] at c3 c4
  replace c1 := mul_left_cancel₀ r' c1
  replace c2 := mul_left_cancel₀ r' c2
  replace c3 := mul_left_cancel₀ r c3
  replace c4 := mul_left_cancel₀ r c4
  have u := Real.sin_sq_add_cos_sq (x / m)
  have u' := Real.sin_sq_add_cos_sq (x' / m)
  have sq : sin s ^ 2 = sin s' ^ 2 := by
    calc sin s ^ 2 = (sin s * cos (x/m)) ^ 2 + (sin s * sin (x/m)) ^ 2 := by
          linear_combination (-(sin s)^2) * u
      _ = sin s' ^ 2 := by rw [c3, c4]; linear_combination ((sin s')^2) * u'
  have zero : ∀ t : ℝ, |t| ≤ 2 → sin t = 0 → t = 0 := fun t ht h => by
    have := Real.pi_gt_three
    rw [abs_le] at ht
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h
  have key : cos (2 * (x / m)) = cos (2 * (x' / m)) ∧ sin (2 * (x / m)) = sin (2 * (x' / m)) := by
    by_cases hs : sin s = 0
    · have hs' : sin s' = 0 := by rw [hs] at sq; exact pow_eq_zero_iff (two_ne_zero) |>.1 (by rw [← sq]; norm_num)
      rw [zero s b hs, zero s' b' hs', Real.cos_zero, one_mul, one_mul] at c1 c2
      exact ⟨c1, c2⟩
    · rw [Real.cos_two_mul, Real.cos_two_mul, Real.sin_two_mul, Real.sin_two_mul]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with e | e
      · rw [← e] at c3 c4
        rw [mul_left_cancel₀ hs c3, mul_left_cancel₀ hs c4]; exact ⟨rfl, rfl⟩
      · have e' : sin s' = - sin s := by linarith
        rw [e', neg_mul, ← mul_neg] at c3 c4
        rw [mul_left_cancel₀ hs c3, mul_left_cancel₀ hs c4]; constructor <;> ring
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj key.1 key.2)
  refine ⟨k, ?_⟩
  field_simp at hk
  linarith

lemma exPhi (m : ℕ) (hm : Odd m) : ∃ Φ : AddCircle (m * π) × ℝ → EuclideanSpace ℝ (Fin 7),
    Topology.IsClosedEmbedding Φ ∧ ∀ q : ℝ × ℝ, Φ ((q.1 : AddCircle (m * π)), q.2) = F m q := by
  have hpos : 0 < (m : ℝ) * π := by have := hm.pos; positivity
  haveI : Fact (0 < (m : ℝ) * π) := ⟨hpos⟩
  have per : ∀ y, Function.Periodic (fun x => F m (x, y)) (m * π) := fun y x => F_shift m hm x y
  let Φ : AddCircle (m * π) × ℝ → EuclideanSpace ℝ (Fin 7) := fun z => (per z.2).lift z.1
  have hΦ : ∀ q : ℝ × ℝ, Φ ((q.1 : AddCircle (m * π)), q.2) = F m q := fun q =>
    (per q.2).lift_coe q.1
  have hq : IsOpenQuotientMap (Prod.map (fun x : ℝ => (x : AddCircle (m * π))) (id : ℝ → ℝ)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk).prodMap IsOpenQuotientMap.id
  have cont : Continuous Φ := by
    rw [hq.isQuotientMap.continuous_iff]
    have : Φ ∘ (Prod.map (fun x : ℝ => (x : AddCircle (m * π))) (id : ℝ → ℝ)) = F m := by
      funext q; exact hΦ q
    rw [this]; exact (cd_F m).continuous
  have inj : Function.Injective Φ := by
    rintro ⟨a, y⟩ ⟨b, y'⟩ h
    induction a using QuotientAddGroup.induction_on with | H x => ?_
    induction b using QuotientAddGroup.induction_on with | H x' => ?_
    rw [show Φ ((x : AddCircle (m * π)), y) = _ from hΦ (x, y),
      show Φ ((x' : AddCircle (m * π)), y') = _ from hΦ (x', y')] at h
    obtain ⟨h1, k, hk⟩ := F_inj m hm x y x' y' h
    refine Prod.ext ?_ h1
    refine (QuotientAddGroup.eq_iff_sub_mem).2 ?_
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [hk]; simp⟩
  have prop : IsProperMap Φ := by
    have e : (fun z : EuclideanSpace ℝ (Fin 7) => z 0) ∘ Φ = Prod.snd := by
      funext ⟨a, y⟩
      induction a using QuotientAddGroup.induction_on with | H x => ?_
      change (Φ ((x : AddCircle (m * π)), y)) 0 = y
      rw [hΦ (x, y)]; rfl
    refine isProperMap_of_comp_of_t2 cont (g := fun z : EuclideanSpace ℝ (Fin 7) => z 0)
      (by fun_prop) ?_
    rw [e]; exact isProperMap_snd_of_compactSpace
  exact ⟨Φ, .of_continuous_injective_isClosedMap cont inj prop.isClosedMap, hΦ⟩

lemma dh_shift (m : ℕ) (hm : Odd m) (p v : ℝ × ℝ) : dh (p + (m * π, 0)) v = - dh p v := by
  simp [dh, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi, hm.neg_one_pow]; ring

lemma hess_eq (p v w : ℝ × ℝ) : hess p v w =
    -(sin p.1 * cos p.2) * (v.1 * w.1 + v.2 * w.2) - cos p.1 * sin p.2 * (v.1 * w.2 + v.2 * w.1) := by
  have e : (fun q => fderiv ℝ height q v) =
      fun q => cos q.1 * cos q.2 * v.1 - sin q.1 * sin q.2 * v.2 := by
    funext q; exact d_height q v
  have f1 := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have f2 := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h := ((f1.cos.mul f2.cos).mul_const v.1).sub ((f1.sin.mul f2.sin).mul_const v.2)
  have h3 : fderiv ℝ (fun q : ℝ × ℝ => cos q.1 * cos q.2 * v.1 - sin q.1 * sin q.2 * v.2) p = _ :=
    h.fderiv
  rw [hess, e, h3]; simp; ring

lemma hess_shift (m : ℕ) (hm : Odd m) (p v w : ℝ × ℝ) :
    hess (p + (m * π, 0)) v w = - hess p v w := by
  simp [hess_eq, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi, hm.neg_one_pow]; ring

end P279976

open P279976 OMA.S_mo_279976_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_279976_c2.main := by
  intro m hm
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.pos.ne'
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p v w
    rw [pb_surface, pb_surface, dh_shift m hm, dh_shift m hm]; ring
  · intro p
    simp only [ConvexAt, ConcaveAt, hess_shift m hm, Left.neg_pos_iff]
  · intro p
    simp only [ConvexAt, ConcaveAt, hess_shift m hm, Left.neg_neg_iff]
  · intro v hv
    rw [hess_eq]
    have : 0 < v.1 * v.1 + v.2 * v.2 := by
      rcases not_and_or.1 (fun h : v.1 = 0 ∧ v.2 = 0 => hv (Prod.ext h.1 h.2)) with h | h
      · nlinarith [mul_self_pos.2 h, mul_self_nonneg v.2]
      · nlinarith [mul_self_pos.2 h, mul_self_nonneg v.1]
    simp; linarith
  · obtain ⟨Φ, h1, h2⟩ := exPhi m hm
    have e : (fun p : ℝ × ℝ => Φ ((p.1 : AddCircle (m * Real.pi)), p.2)) = F m := funext h2
    refine ⟨Φ, h1, ?_, ?_⟩
    · rw [e]; exact cd_F m
    · intro p v w
      rw [e, pb_F _ h0, pb_surface]
