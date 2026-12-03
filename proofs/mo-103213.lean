import OMAStatements.S_mo_103213

open Topology

namespace Y3MO103213

abbrev XBase : Type :=
  {p : ℝ × ℂ // ‖p.2‖ = 1 ∧ (p.1 = 0 → p.2 ≠ -1) ∧ (p.1 ≠ 0 → p.2 ≠ 1)}

abbrev ESpace : Type :=
  {p : ℝ × ℂ // ‖p.2‖ = 1 ∧ (p.1 = 0 → p.2 ^ 2 ≠ -1) ∧ (p.1 ≠ 0 → p.2 ^ 2 ≠ 1)}

def fMap (x : XBase) : ℝ := x.1.1

def piMap (e : ESpace) : XBase :=
  ⟨(e.1.1, e.1.2 ^ 2), by
    refine ⟨?_, e.2.2.1, e.2.2.2⟩
    rw [norm_pow, e.2.1, one_pow]⟩

lemma fMap_continuous : Continuous fMap :=
  continuous_fst.comp continuous_subtype_val

lemma piMap_continuous : Continuous piMap := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).pow 2)

lemma fMap_surjective : Function.Surjective fMap := by
  intro y
  refine ⟨⟨(y, Complex.I), by
    refine ⟨Complex.norm_I, ?_, ?_⟩
    · intro _; intro h; have := congrArg Complex.im h; simp at this
    · intro _; intro h; have := congrArg Complex.im h; simp at this⟩, rfl⟩

-- Algebraic helper: for w₀ on the unit circle, the open half-circle {w | 0 < (w * star w₀).re}
-- maps bijectively and continuously onto {z | ‖z‖ = 1 ∧ z ≠ -w₀^2} via w ↦ w^2,
-- with inverse z ↦ (z * star w₀ + w₀) / ‖z * star w₀ + w₀‖.

noncomputable def sqrtBranch (w₀ z : ℂ) : ℂ :=
  ((‖z * star w₀ + w₀‖ : ℝ) : ℂ)⁻¹ * (z * star w₀ + w₀)

lemma unit_mul_star {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  change z * starRingEnd ℂ z = 1
  rw [Complex.mul_conj', hz, Complex.ofReal_one, one_pow]

lemma star_mul_unit {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, unit_mul_star hz]

lemma sqrtBranch_denom_ne_zero {w₀ z : ℂ} (hw₀ : ‖w₀‖ = 1) (hz : z ≠ -w₀ ^ 2) :
    z * star w₀ + w₀ ≠ 0 := by
  intro h
  apply hz
  have h1 : (z * star w₀ + w₀) * w₀ = 0 := by rw [h, zero_mul]
  have h2 : z * (star w₀ * w₀) + w₀ ^ 2 = 0 := by linear_combination h1
  rw [star_mul_unit hw₀, mul_one] at h2
  linear_combination h2

lemma norm_sqrtBranch {w₀ z : ℂ} (hw₀ : ‖w₀‖ = 1) (hz : z ≠ -w₀ ^ 2) :
    ‖sqrtBranch w₀ z‖ = 1 := by
  unfold sqrtBranch
  have hne : z * star w₀ + w₀ ≠ 0 := sqrtBranch_denom_ne_zero hw₀ hz
  have hpos : 0 < ‖z * star w₀ + w₀‖ := norm_pos_iff.mpr hne
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']

lemma sqrtBranch_sq {w₀ z : ℂ} (hw₀ : ‖w₀‖ = 1) (hz : ‖z‖ = 1) (hne : z ≠ -w₀ ^ 2) :
    (sqrtBranch w₀ z) ^ 2 = z := by
  unfold sqrtBranch
  set u : ℂ := z * star w₀ + w₀
  have hu : u ≠ 0 := sqrtBranch_denom_ne_zero hw₀ hne
  have hnorm_sq : ((‖u‖ : ℝ) : ℂ) ^ 2 = u * star u := by
    change ((‖u‖ : ℝ) : ℂ) ^ 2 = u * starRingEnd ℂ u
    rw [Complex.mul_conj']
  have hstar_u : star u = star z * w₀ + star w₀ := by
    simp [u]
  have hrel' : u ^ 2 = z * ((‖u‖ : ℝ) : ℂ) ^ 2 := by
    rw [hnorm_sq, hstar_u]
    have h1 : z * star z = 1 := unit_mul_star hz
    have h2 : w₀ * star w₀ = 1 := unit_mul_star hw₀
    calc
      u ^ 2 = z ^ 2 * (star w₀) ^ 2 + 2 * z * (w₀ * star w₀) + w₀ ^ 2 := by
        simp only [u]; ring
      _ = z ^ 2 * (star w₀) ^ 2 + 2 * z * 1 + w₀ ^ 2 := by rw [h2]
      _ = z * (z * (star w₀) ^ 2 + 2 + star z * w₀ ^ 2) := by
        linear_combination -(w₀ ^ 2) * h1
      _ = z * (z * (star w₀) ^ 2 + (z * star z) * (w₀ * star w₀) + (w₀ * star w₀) + star z * w₀ ^ 2) := by
        rw [h1, h2]; ring
      _ = z * ((z * star w₀ + w₀) * (star z * w₀ + star w₀)) := by ring
  have hnorm_ne : ((‖u‖ : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  rw [mul_pow, inv_pow, hrel']
  field_simp [hnorm_ne]

lemma sqrtBranch_re_pos {w₀ z : ℂ} (hw₀ : ‖w₀‖ = 1) (hz : ‖z‖ = 1) (hne : z ≠ -w₀ ^ 2) :
    0 < (sqrtBranch w₀ z * star w₀).re := by
  unfold sqrtBranch
  set u : ℂ := z * star w₀ + w₀
  have hu : u ≠ 0 := sqrtBranch_denom_ne_zero hw₀ hne
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hval : ((‖u‖ : ℝ) : ℂ)⁻¹ * u * star w₀ = ((‖u‖ : ℝ) : ℂ)⁻¹ * (z * (star w₀) ^ 2 + 1) := by
    have h2 : w₀ * star w₀ = 1 := unit_mul_star hw₀
    simp only [u]
    linear_combination ((‖u‖ : ℝ) : ℂ)⁻¹ * h2
  rw [hval, show ((‖u‖ : ℝ) : ℂ)⁻¹ = ((‖u‖⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  apply mul_pos (inv_pos.mpr hpos)
  have hnorm_q : ‖z * (star w₀) ^ 2‖ = 1 := by
    rw [norm_mul, norm_pow, hz, norm_star, hw₀, one_pow, mul_one]
  have hq_ne : z * (star w₀) ^ 2 ≠ -1 := by
    intro h
    apply hne
    have h1 : (z * (star w₀) ^ 2) * w₀ ^ 2 = (-1) * w₀ ^ 2 := congrArg (· * w₀ ^ 2) h
    have h2 : (star w₀ * w₀) ^ 2 = 1 := by rw [star_mul_unit hw₀, one_pow]
    linear_combination h1 - z * h2
  have hle : (z * (star w₀) ^ 2).re ≥ -1 := by
    have := Complex.abs_re_le_norm (z * (star w₀) ^ 2)
    rw [hnorm_q] at this
    linarith [(abs_le.mp this).1]
  have hgt : -1 < (z * (star w₀) ^ 2).re := by
    by_contra hnot
    have hre : (z * (star w₀) ^ 2).re = -1 := by linarith
    have him : (z * (star w₀) ^ 2).im = 0 := by
      have hsq := Complex.normSq_eq_norm_sq (z * (star w₀) ^ 2)
      rw [hnorm_q, Complex.normSq_apply, hre] at hsq
      nlinarith
    apply hq_ne
    apply Complex.ext
    · simpa using hre
    · simpa using him
  simp only [Complex.add_re, Complex.one_re]
  linarith

lemma sqrtBranch_left_inv {w₀ w : ℂ} (hw₀ : ‖w₀‖ = 1) (hw : ‖w‖ = 1)
    (hre : 0 < (w * star w₀).re) :
    sqrtBranch w₀ (w ^ 2) = w := by
  unfold sqrtBranch
  set c : ℝ := (w * star w₀).re
  have hsum : w ^ 2 * star w₀ + w₀ = ((2 * c : ℝ) : ℂ) * w := by
    have h1 : w * star w = 1 := unit_mul_star hw
    have h2 : w₀ * star w₀ = 1 := unit_mul_star hw₀
    have hconj : star (w * star w₀) = star w * w₀ := by simp
    have h2c : ((2 * c : ℝ) : ℂ) = w * star w₀ + star w * w₀ := by
      have := Complex.add_conj (w * star w₀)
      change (w * star w₀) + star (w * star w₀) = ((2 * c : ℝ) : ℂ) at this
      rw [hconj] at this
      exact this.symm
    rw [h2c]
    linear_combination -w₀ * h1
  rw [hsum, norm_mul, Complex.norm_real, hw, mul_one, Real.norm_of_nonneg (by linarith)]
  have hcne : ((2 * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  field_simp [hcne]

lemma sq_ne_neg_sq_of_re_pos {w₀ w : ℂ} (hw₀ : ‖w₀‖ = 1) (hw : ‖w‖ = 1)
    (hre : 0 < (w * star w₀).re) :
    w ^ 2 ≠ -w₀ ^ 2 := by
  intro h
  set q : ℂ := w * star w₀
  have h1 : q ^ 2 = -1 := by
    have h2 : (star w₀ * w₀) ^ 2 = 1 := by rw [star_mul_unit hw₀, one_pow]
    change (w * star w₀) ^ 2 = -1
    linear_combination (star w₀) ^ 2 * h - h2
  have hre_sq : (q ^ 2).re = -1 := by rw [h1]; simp
  have him_sq : (q ^ 2).im = 0 := by rw [h1]; simp
  simp only [sq, Complex.mul_re, Complex.mul_im] at hre_sq him_sq
  have hnorm : q.re ^ 2 + q.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq q
    rw [show ‖q‖ = 1 by simp only [q, norm_mul, norm_star, hw, hw₀, mul_one],
      Complex.normSq_apply] at this
    linarith
  nlinarith

lemma piMap_isLocalHomeomorph : IsLocalHomeomorph piMap := by
  refine IsLocalHomeomorph.mk piMap fun e₀ => ?_
  let w₀ : ℂ := e₀.1.2
  have hw₀ : ‖w₀‖ = 1 := e₀.2.1
  let S : Set ESpace := {e | 0 < (e.1.2 * star w₀).re}
  let T : Set XBase := {x | x.1.2 ≠ -w₀ ^ 2}
  have hS_open : IsOpen S := by
    have hc : Continuous (fun e : ESpace => (e.1.2 * star w₀).re) :=
      Complex.continuous_re.comp ((continuous_snd.comp continuous_subtype_val).mul continuous_const)
    exact isOpen_lt continuous_const hc
  have hT_open : IsOpen T := by
    have hc : Continuous (fun x : XBase => x.1.2) := continuous_snd.comp continuous_subtype_val
    exact isOpen_ne.preimage hc
  have he₀S : e₀ ∈ S := by
    change 0 < (w₀ * star w₀).re
    rw [unit_mul_star hw₀]
    simp
  let invFun : XBase → ESpace := fun x =>
    if hx : x ∈ T then
      ⟨(x.1.1, sqrtBranch w₀ x.1.2), by
        have hsq := sqrtBranch_sq hw₀ x.2.1 hx
        refine ⟨norm_sqrtBranch hw₀ hx, ?_, ?_⟩
        · intro h0; rw [hsq]; exact x.2.2.1 h0
        · intro h0; rw [hsq]; exact x.2.2.2 h0⟩
    else e₀
  have hinv_cont : ContinuousOn invFun T := by
    have hcont_val : ContinuousOn (fun x : XBase => (x.1.1, sqrtBranch w₀ x.1.2)) T := by
      refine (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk ?_
      unfold sqrtBranch
      have hu : Continuous (fun x : XBase => x.1.2 * star w₀ + w₀) :=
        ((continuous_snd.comp continuous_subtype_val).mul continuous_const).add continuous_const
      refine ContinuousOn.mul ?_ hu.continuousOn
      refine ContinuousOn.inv₀ (Complex.continuous_ofReal.comp hu.norm).continuousOn ?_
      intro x hx
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sqrtBranch_denom_ne_zero hw₀ hx))
    have hmk : ContinuousOn (fun x : XBase => invFun x) T := by
      rw [continuousOn_iff_continuous_restrict]
      refine Continuous.subtype_mk ?_ _
      exact (continuousOn_iff_continuous_restrict.mp hcont_val).congr fun x => by
        change (x.1.1.1, sqrtBranch w₀ x.1.1.2) = (invFun x.1).1
        dsimp only [invFun]
        rw [dif_pos x.2]
    exact hmk
  let ph : OpenPartialHomeomorph ESpace XBase := {
    toFun := piMap
    invFun := invFun
    source := S
    target := T
    map_source' := fun e he => sq_ne_neg_sq_of_re_pos hw₀ e.2.1 he
    map_target' := fun x hx => by
      change 0 < ((invFun x).1.2 * star w₀).re
      dsimp only [invFun]
      rw [dif_pos hx]
      exact sqrtBranch_re_pos hw₀ x.2.1 hx
    left_inv' := fun e he => by
      have hTmem : piMap e ∈ T := sq_ne_neg_sq_of_re_pos hw₀ e.2.1 he
      apply Subtype.ext
      apply Prod.ext
      · dsimp only [invFun]; rw [dif_pos hTmem]; rfl
      · dsimp only [invFun]; rw [dif_pos hTmem]
        exact sqrtBranch_left_inv hw₀ e.2.1 he
    right_inv' := fun x hx => by
      apply Subtype.ext
      apply Prod.ext
      · dsimp only [invFun]; rw [dif_pos hx]; rfl
      · dsimp only [invFun]; rw [dif_pos hx]
        exact sqrtBranch_sq hw₀ x.2.1 hx
    open_source := hS_open
    open_target := hT_open
    continuousOn_toFun := piMap_continuous.continuousOn
    continuousOn_invFun := hinv_cont
  }
  exact ⟨ph, he₀S, fun _ _ => rfl⟩

lemma fMap_isOpenMap : IsOpenMap fMap := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rcases hy with ⟨x, hxU, rfl⟩
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hVopen, hVU⟩
  have hxV : x.1 ∈ V := by rw [← hVU] at hxU; exact hxU
  rw [Metric.isOpen_iff] at hVopen
  obtain ⟨r, hrpos, hrball⟩ := hVopen x.1 hxV
  rw [Metric.mem_nhds_iff]
  refine ⟨r, hrpos, ?_⟩
  intro y' hy'
  -- Find z' on unit circle within distance < r of x.1.2 with z' ≠ 1 and z' ≠ -1
  let w₀ : ℂ := x.1.2
  have hw₀ : ‖w₀‖ = 1 := x.2.1
  let δ : ℝ := min (r / 8) (1 / 8)
  have hδpos : 0 < δ := by positivity
  have hδr : δ ≤ r / 8 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 8 := min_le_right _ _
  let z1 : ℂ := ((‖w₀ + (δ : ℂ) * Complex.I * w₀‖ : ℝ) : ℂ)⁻¹ * (w₀ + (δ : ℂ) * Complex.I * w₀)
  let z2 : ℂ := ((‖w₀ + ((2 * δ : ℝ) : ℂ) * Complex.I * w₀‖ : ℝ) : ℂ)⁻¹ * (w₀ + ((2 * δ : ℝ) : ℂ) * Complex.I * w₀)
  let z3 : ℂ := ((‖w₀ + ((3 * δ : ℝ) : ℂ) * Complex.I * w₀‖ : ℝ) : ℂ)⁻¹ * (w₀ + ((3 * δ : ℝ) : ℂ) * Complex.I * w₀)
  have hclose : ∀ t : ℝ, 0 < t → t < r / 2 → t ≤ 1 →
      let q := ((‖w₀ + (t : ℂ) * Complex.I * w₀‖ : ℝ) : ℂ)⁻¹ * (w₀ + (t : ℂ) * Complex.I * w₀)
      ‖q‖ = 1 ∧ dist q w₀ < r ∧ q = ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)⁻¹ * ((1 + (t : ℂ) * Complex.I) * w₀) := by
    intro t htpos htr ht1
    have hfac : w₀ + (t : ℂ) * Complex.I * w₀ = (1 + (t : ℂ) * Complex.I) * w₀ := by ring
    have hnorm1 : ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt (1 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    have hnorm_tot : ‖w₀ + (t : ℂ) * Complex.I * w₀‖ = Real.sqrt (1 + t ^ 2) := by
      rw [hfac, norm_mul, hw₀, mul_one, hnorm1]
    have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hq_eq : ((‖w₀ + (t : ℂ) * Complex.I * w₀‖ : ℝ) : ℂ)⁻¹ * (w₀ + (t : ℂ) * Complex.I * w₀) =
        ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)⁻¹ * ((1 + (t : ℂ) * Complex.I) * w₀) := by
      rw [hnorm_tot, hfac]
    refine ⟨?_, ?_, hq_eq⟩
    · rw [hq_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le,
        norm_mul, hw₀, mul_one, hnorm1, inv_mul_cancel₀ hsq_pos.ne']
    · rw [dist_eq_norm, hq_eq]
      have hdiff : ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)⁻¹ * ((1 + (t : ℂ) * Complex.I) * w₀) - w₀ =
          (((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)⁻¹ * (1 - (Real.sqrt (1 + t ^ 2) : ℂ) + (t : ℂ) * Complex.I)) * w₀ := by
        have hne : ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
        field_simp [hne]
        ring
      rw [hdiff, norm_mul, hw₀, mul_one, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hsq_pos.le]
      have hge1 : 1 ≤ Real.sqrt (1 + t ^ 2) := by
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hle_tri : ‖(1 : ℂ) - (Real.sqrt (1 + t ^ 2) : ℂ) + (t : ℂ) * Complex.I‖ ≤
          ‖(1 : ℂ) - (Real.sqrt (1 + t ^ 2) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      have h1_part : ‖(1 : ℂ) - (Real.sqrt (1 + t ^ 2) : ℂ)‖ = Real.sqrt (1 + t ^ 2) - 1 := by
        rw [show (1 : ℂ) - (Real.sqrt (1 + t ^ 2) : ℂ) = ((1 - Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) by simp,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        ring
      have h2_part : ‖(t : ℂ) * Complex.I‖ = t := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg htpos.le]
      have hsqrt_le : Real.sqrt (1 + t ^ 2) - 1 ≤ t := by
        have hsq : Real.sqrt (1 + t ^ 2) ≤ 1 + t := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
        linarith
      have hinv_le : (Real.sqrt (1 + t ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      have hbound : (Real.sqrt (1 + t ^ 2))⁻¹ * ‖(1 : ℂ) - (Real.sqrt (1 + t ^ 2) : ℂ) + (t : ℂ) * Complex.I‖ ≤ 2 * t := by
        calc
          (Real.sqrt (1 + t ^ 2))⁻¹ * ‖(1 : ℂ) - (Real.sqrt (1 + t ^ 2) : ℂ) + (t : ℂ) * Complex.I‖
            ≤ 1 * (Real.sqrt (1 + t ^ 2) - 1 + t) := by
              apply mul_le_mul hinv_le (by rw [h1_part, h2_part] at hle_tri; exact hle_tri) (norm_nonneg _) zero_le_one
          _ ≤ 2 * t := by linarith
      linarith
  have h1 := hclose δ hδpos (by linarith) (by linarith)
  have h2 := hclose (2 * δ) (by linarith) (by linarith) (by linarith)
  have h3 := hclose (3 * δ) (by linarith) (by linarith) (by linarith)
  -- The three points z1, z2, z3 are pairwise distinct since their ratios with w₀ have distinct im/re ratios t
  have hdist_t : ∀ s t : ℝ, 0 < s → 0 < t → s ≠ t →
      ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ)⁻¹ * ((1 + (s : ℂ) * Complex.I) * w₀) ≠
      ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)⁻¹ * ((1 + (t : ℂ) * Complex.I) * w₀) := by
    intro s t hs ht hne heq
    have hw0_ne : w₀ ≠ 0 := by intro h; rw [h, norm_zero] at hw₀; norm_num at hw₀
    have hcancel : ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ)⁻¹ * (1 + (s : ℂ) * Complex.I) =
        ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)⁻¹ * (1 + (t : ℂ) * Complex.I) := by
      apply mul_right_cancel₀ hw0_ne
      simpa [mul_assoc] using heq
    have hre := congrArg Complex.re hcancel
    have him := congrArg Complex.im hcancel
    simp only [show ∀ a : ℝ, ((a : ℝ) : ℂ)⁻¹ = ((a⁻¹ : ℝ) : ℂ) by intro a; simp,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add] at hre him
    have hpos_s : 0 < (Real.sqrt (1 + s ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    rw [hre] at him
    have : s = t := by nlinarith
    exact hne this
  have h12 : z1 ≠ z2 := by dsimp only [z1, z2]; rw [h1.2.2, h2.2.2]; exact hdist_t δ (2 * δ) hδpos (by linarith) (by linarith)
  have h13 : z1 ≠ z3 := by dsimp only [z1, z3]; rw [h1.2.2, h3.2.2]; exact hdist_t δ (3 * δ) hδpos (by linarith) (by linarith)
  have h23 : z2 ≠ z3 := by dsimp only [z2, z3]; rw [h2.2.2, h3.2.2]; exact hdist_t (2 * δ) (3 * δ) (by linarith) (by linarith) (by linarith)
  have hex : ∃ z' : ℂ, ‖z'‖ = 1 ∧ dist z' w₀ < r ∧ z' ≠ 1 ∧ z' ≠ -1 := by
    by_cases h1a : z1 ≠ 1 ∧ z1 ≠ -1
    · exact ⟨z1, h1.1, h1.2.1, h1a.1, h1a.2⟩
    · by_cases h2a : z2 ≠ 1 ∧ z2 ≠ -1
      · exact ⟨z2, h2.1, h2.2.1, h2a.1, h2a.2⟩
      · refine ⟨z3, h3.1, h3.2.1, ?_, ?_⟩
        · intro hz3; push_neg at h1a h2a
          by_cases h11 : z1 = 1
          · exact h13 (h11.trans hz3.symm)
          · have h1m := h1a h11
            by_cases h21 : z2 = 1
            · exact h23 (h21.trans hz3.symm)
            · exact h12 (h1m.trans (h2a h21).symm)
        · intro hz3; push_neg at h1a h2a
          by_cases h11 : z1 = 1
          · by_cases h21 : z2 = 1
            · exact h12 (h11.trans h21.symm)
            · exact h23 ((h2a h21).trans hz3.symm)
          · exact h13 ((h1a h11).trans hz3.symm)
  rcases hex with ⟨z', hz'norm, hz'dist, hz'ne1, hz'nem1⟩
  let x' : XBase := ⟨(y', z'), hz'norm, fun _ => hz'nem1, fun _ => hz'ne1⟩
  refine ⟨x', ?_, rfl⟩
  rw [← hVU]
  apply hrball
  rw [Metric.mem_ball, Prod.dist_eq]
  exact max_lt (Metric.mem_ball.mp hy') hz'dist

-- Path-connectedness of each fiber fMap ⁻¹' {y}
noncomputable def arcParam (w₀ : ℂ) (t : ℝ) : ℂ :=
  ((‖(1 : ℂ) + (t : ℂ) * Complex.I‖ : ℝ) : ℂ)⁻¹ * ((1 + (t : ℂ) * Complex.I) * w₀)

lemma norm_arcParam {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) (t : ℝ) : ‖arcParam w₀ t‖ = 1 := by
  unfold arcParam
  have hne : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hpos : 0 < ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ := norm_pos_iff.mpr hne
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    norm_mul, hw₀, mul_one, inv_mul_cancel₀ hpos.ne']

lemma arcParam_re_pos {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) (t : ℝ) :
    0 < (arcParam w₀ t * star w₀).re := by
  unfold arcParam
  have hne : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hpos : 0 < ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ := norm_pos_iff.mpr hne
  have hval : ((‖(1 : ℂ) + (t : ℂ) * Complex.I‖ : ℝ) : ℂ)⁻¹ * ((1 + (t : ℂ) * Complex.I) * w₀) * star w₀ =
      ((‖(1 : ℂ) + (t : ℂ) * Complex.I‖⁻¹ : ℝ) : ℂ) * (1 + (t : ℂ) * Complex.I) := by
    have h2 : w₀ * star w₀ = 1 := unit_mul_star hw₀
    simp only [Complex.ofReal_inv]
    linear_combination ((‖(1 : ℂ) + (t : ℂ) * Complex.I‖ : ℝ) : ℂ)⁻¹ * (1 + (t : ℂ) * Complex.I) * h2
  rw [hval, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  exact inv_pos.mpr hpos

lemma arcParam_continuous (w₀ : ℂ) : Continuous (arcParam w₀) := by
  unfold arcParam
  have hu : Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine Continuous.mul ?_ (hu.mul continuous_const)
  refine Continuous.inv₀ (Complex.continuous_ofReal.comp hu.norm) ?_
  intro t
  apply Complex.ofReal_ne_zero.mpr
  apply norm_ne_zero_iff.mpr
  intro h; have := congrArg Complex.re h; simp at this

lemma arcParam_surj_half {w₀ w : ℂ} (hw₀ : ‖w₀‖ = 1) (hw : ‖w‖ = 1)
    (hre : 0 < (w * star w₀).re) :
    ∃ t : ℝ, arcParam w₀ t = w := by
  let q : ℂ := w * star w₀
  have hqnorm : ‖q‖ = 1 := by rw [norm_mul, norm_star, hw, hw₀, mul_one]
  refine ⟨q.im / q.re, ?_⟩
  unfold arcParam
  have hqre_ne : q.re ≠ 0 := hre.ne'
  have h1 : (1 : ℂ) + ((q.im / q.re : ℝ) : ℂ) * Complex.I = ((q.re⁻¹ : ℝ) : ℂ) * q := by
    apply Complex.ext <;> simp [div_eq_mul_inv, hqre_ne, mul_comm]
  rw [h1, norm_mul, Complex.norm_real, hqnorm, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hre.le)]
  have hinv_re : ((q.re⁻¹ : ℝ) : ℂ)⁻¹ * ((q.re⁻¹ : ℝ) : ℂ) = 1 := by
    have hne : ((q.re⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hqre_ne)
    exact inv_mul_cancel₀ hne
  have hqw : q * w₀ = w := by
    simp only [q, mul_assoc, star_mul_unit hw₀, mul_one]
  calc
    ((q.re⁻¹ : ℝ) : ℂ)⁻¹ * (((q.re⁻¹ : ℝ) : ℂ) * q * w₀)
      = (((q.re⁻¹ : ℝ) : ℂ)⁻¹ * ((q.re⁻¹ : ℝ) : ℂ)) * (q * w₀) := by ring
    _ = 1 * w := by rw [hinv_re, hqw]
    _ = w := one_mul w

lemma fMap_fiber_pathConnected (y : ℝ) : IsPathConnected (fMap ⁻¹' {y}) := by
  by_cases hy : y = 0
  · subst hy
    let g : ℝ → XBase := fun t =>
      ⟨(0, (arcParam 1 t) ^ 2), by
        refine ⟨by rw [norm_pow, norm_arcParam norm_one t, one_pow], ?_, fun h => absurd rfl h⟩
        intro _
        simpa using sq_ne_neg_sq_of_re_pos norm_one (norm_arcParam norm_one t) (arcParam_re_pos norm_one t)⟩
    have hg_cont : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.prodMk ((arcParam_continuous 1).pow 2)
    have hrange : Set.range g = fMap ⁻¹' {0} := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩; rfl
      · intro hx
        have hx0 : x.1.1 = 0 := hx
        let w := sqrtBranch 1 x.1.2
        have hne : x.1.2 ≠ -(1 : ℂ) ^ 2 := by simpa using x.2.2.1 hx0
        have hw_norm : ‖w‖ = 1 := norm_sqrtBranch norm_one hne
        have hw_re : 0 < (w * star (1 : ℂ)).re := sqrtBranch_re_pos norm_one x.2.1 hne
        obtain ⟨t, ht⟩ := arcParam_surj_half norm_one hw_norm hw_re
        refine ⟨t, Subtype.ext (Prod.ext hx0.symm ?_)⟩
        simp only [g, ht]
        exact sqrtBranch_sq norm_one x.2.1 hne
    rw [← hrange, ← Set.image_univ]
    exact isPathConnected_univ.image hg_cont
  · let g : ℝ → XBase := fun t =>
      ⟨(y, (arcParam Complex.I t) ^ 2), by
        refine ⟨by rw [norm_pow, norm_arcParam Complex.norm_I t, one_pow], fun h => absurd h hy, ?_⟩
        intro _
        have hne := sq_ne_neg_sq_of_re_pos Complex.norm_I (norm_arcParam Complex.norm_I t) (arcParam_re_pos Complex.norm_I t)
        simpa [Complex.I_sq] using hne⟩
    have hg_cont : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.prodMk ((arcParam_continuous Complex.I).pow 2)
    have hrange : Set.range g = fMap ⁻¹' {y} := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩; rfl
      · intro hx
        have hxy : x.1.1 = y := hx
        let w := sqrtBranch Complex.I x.1.2
        have hne : x.1.2 ≠ -(Complex.I) ^ 2 := by simpa [Complex.I_sq] using x.2.2.2 (hxy.symm ▸ hy)
        have hw_norm : ‖w‖ = 1 := norm_sqrtBranch Complex.norm_I hne
        have hw_re : 0 < (w * star Complex.I).re := sqrtBranch_re_pos Complex.norm_I x.2.1 hne
        obtain ⟨t, ht⟩ := arcParam_surj_half Complex.norm_I hw_norm hw_re
        refine ⟨t, Subtype.ext (Prod.ext hxy.symm ?_)⟩
        simp only [g, ht]
        exact sqrtBranch_sq Complex.norm_I x.2.1 hne
    rw [← hrange, ← Set.image_univ]
    exact isPathConnected_univ.image hg_cont

-- Triviality of ESpace over every fiber fMap ⁻¹' {y}
lemma fiber_trivial (y : ℝ) :
    ∃ (S : Type) (t : TopologicalSpace S) (_ : @DiscreteTopology S t),
      ∃ φ : {e : ESpace // fMap (piMap e) = y} ≃ₜ (S × {x : XBase // fMap x = y}),
        ∀ e, ((φ e).2 : XBase) = piMap e.1 := by
  let w₀ : ℂ := if y = 0 then 1 else Complex.I
  have hw₀ : ‖w₀‖ = 1 := by
    by_cases hy : y = 0 <;> simp [w₀, hy]
  have hw₀_ne : ∀ x : {x : XBase // fMap x = y}, x.1.1.2 ≠ -w₀ ^ 2 := by
    intro x
    by_cases hy : y = 0
    · simp only [w₀, if_pos hy, one_pow]
      exact x.1.2.2.1 (x.2.trans hy)
    · simp only [w₀, if_neg hy, Complex.I_sq, neg_neg]
      exact x.1.2.2.2 (fun h0 => hy (x.2.symm.trans h0))
  have hre_ne_zero : ∀ e : {e : ESpace // fMap (piMap e) = y}, (e.1.1.2 * star w₀).re ≠ 0 := by
    intro e hre0
    set q : ℂ := e.1.1.2 * star w₀
    have hnorm : ‖q‖ = 1 := by
      simp only [q, norm_mul, norm_star, e.1.2.1, hw₀, mul_one]
    have him_sq : q.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq q
      rw [hnorm, Complex.normSq_apply, hre0] at this
      linarith
    have hsq_neg1 : q ^ 2 = -1 := by
      apply Complex.ext
      · simp only [sq, Complex.mul_re, hre0, zero_mul, zero_sub, Complex.neg_re, Complex.one_re]
        nlinarith
      · simp [sq, Complex.mul_im, hre0]
    have hesq : e.1.1.2 ^ 2 = -w₀ ^ 2 := by
      have h2 : (star w₀ * w₀) ^ 2 = 1 := by rw [star_mul_unit hw₀, one_pow]
      change (e.1.1.2 * star w₀) ^ 2 = -1 at hsq_neg1
      linear_combination w₀ ^ 2 * hsq_neg1 - e.1.1.2 ^ 2 * h2
    exact hw₀_ne ⟨piMap e.1, e.2⟩ hesq
  let toFun : {e : ESpace // fMap (piMap e) = y} → Bool × {x : XBase // fMap x = y} :=
    fun e => (decide (0 < (e.1.1.2 * star w₀).re), ⟨piMap e.1, e.2⟩)
  let invFun : Bool × {x : XBase // fMap x = y} → {e : ESpace // fMap (piMap e) = y} :=
    fun p =>
      let sgn : ℂ := if p.1 then 1 else -1
      ⟨⟨(p.2.1.1.1, sgn * sqrtBranch w₀ p.2.1.1.2), by
        have hne := hw₀_ne p.2
        have hsq : (sgn * sqrtBranch w₀ p.2.1.1.2) ^ 2 = p.2.1.1.2 := by
          rw [mul_pow, sqrtBranch_sq hw₀ p.2.1.2.1 hne]
          cases p.1 <;> simp [sgn]
        refine ⟨?_, ?_, ?_⟩
        · rw [norm_mul, norm_sqrtBranch hw₀ hne, mul_one]
          cases h : p.1 <;> simp [sgn, h]
        · intro h0; rw [hsq]; exact p.2.1.2.2.1 h0
        · intro h0; rw [hsq]; exact p.2.1.2.2.2 h0⟩, p.2.2⟩
  let φ : {e : ESpace // fMap (piMap e) = y} ≃ₜ (Bool × {x : XBase // fMap x = y}) := {
    toFun := toFun
    invFun := invFun
    left_inv := fun e => by
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · rfl
      · dsimp only [toFun, invFun, piMap]
        by_cases hpos : 0 < (e.1.1.2 * star w₀).re
        · simp only [decide_eq_true hpos, ite_true, one_mul]
          exact sqrtBranch_left_inv hw₀ e.1.2.1 hpos
        · have hneg : 0 < ((-e.1.1.2) * star w₀).re := by
            have hne := hre_ne_zero e
            simp only [neg_mul, Complex.neg_re]
            have : (e.1.1.2 * star w₀).re < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
            linarith
          simp only [decide_eq_false hpos, Bool.false_eq_true, ite_false]
          have hsq : e.1.1.2 ^ 2 = (-e.1.1.2) ^ 2 := by ring
          rw [hsq, sqrtBranch_left_inv hw₀ (by rw [norm_neg]; exact e.1.2.1) hneg]
          ring
    right_inv := fun ⟨b, x⟩ => by
      apply Prod.ext
      · dsimp only [toFun, invFun]
        have hpos := sqrtBranch_re_pos hw₀ x.1.2.1 (hw₀_ne x)
        cases b
        · simp only [Bool.false_eq_true, ite_false, neg_mul, one_mul, Complex.neg_re]
          exact decide_eq_false (by linarith)
        · simp only [ite_true, one_mul]
          exact decide_eq_true hpos
      · apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · rfl
        · dsimp only [toFun, invFun, piMap]
          rw [mul_pow, sqrtBranch_sq hw₀ x.1.2.1 (hw₀_ne x)]
          cases b <;> simp
    continuous_toFun := by
      refine Continuous.prodMk ?_ (Continuous.subtype_mk (piMap_continuous.comp continuous_subtype_val) _)
      rw [continuous_discrete_rng]
      intro b
      have hc : Continuous (fun e : {e : ESpace // fMap (piMap e) = y} => (e.1.1.2 * star w₀).re) :=
        Complex.continuous_re.comp ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const)
      cases b
      · have hpre : (fun e : {e : ESpace // fMap (piMap e) = y} => decide (0 < (e.1.1.2 * star w₀).re)) ⁻¹' {false} =
            {e | (e.1.1.2 * star w₀).re < 0} := by
          ext e
          simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, Set.mem_setOf_eq]
          exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (hre_ne_zero e), fun h => not_lt.mpr h.le⟩
        rw [hpre]
        exact isOpen_lt hc continuous_const
      · have hpre : (fun e : {e : ESpace // fMap (piMap e) = y} => decide (0 < (e.1.1.2 * star w₀).re)) ⁻¹' {true} =
            {e | 0 < (e.1.1.2 * star w₀).re} := by
          ext e; simp
        rw [hpre]
        exact isOpen_lt continuous_const hc
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).prodMk ?_
      have hsgn : Continuous (fun p : Bool × {x : XBase // fMap x = y} => if p.1 then (1 : ℂ) else -1) :=
        (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℂ) else -1)).comp continuous_fst
      have hsqrt : Continuous (fun p : Bool × {x : XBase // fMap x = y} => sqrtBranch w₀ p.2.1.1.2) := by
        unfold sqrtBranch
        have hu : Continuous (fun p : Bool × {x : XBase // fMap x = y} => p.2.1.1.2 * star w₀ + w₀) :=
          ((continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).mul continuous_const).add continuous_const
        refine Continuous.mul ?_ hu
        refine Continuous.inv₀ (Complex.continuous_ofReal.comp hu.norm) ?_
        intro p
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sqrtBranch_denom_ne_zero hw₀ (hw₀_ne p.2)))
      exact hsgn.mul hsqrt
  }
  exact ⟨Bool, inferInstance, inferInstance, φ, fun _ => rfl⟩

-- Helper: any continuous map from ℝ into a fiber p ⁻¹' {y} of a local homeomorphism p is constant.
lemma const_of_localHomeomorph_fiber {G : Type} [TopologicalSpace G] {p : G → ℝ}
    (hp : IsLocalHomeomorph p) (y : ℝ) (c : ℝ → G) (hc : Continuous c)
    (hpy : ∀ t, p (c t) = y) :
    ∀ t₁ t₂ : ℝ, c t₁ = c t₂ := by
  intro t₁ t₂
  let g₀ := c t₁
  have hclopen : IsClopen {t : ℝ | c t = g₀} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨U, hUopen, hctU, hUinj⟩ := hp.isLocallyInjective (c t)
      have hmem : c ⁻¹' U ∈ 𝓝 t := hc.continuousAt.preimage_mem_nhds (hUopen.mem_nhds hctU)
      refine Filter.mem_of_superset hmem ?_
      intro s hs hEq
      apply ht
      exact (hUinj hctU hs ((hpy t).trans (hpy s).symm)).trans hEq
    · rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨U, hUopen, hctU, hUinj⟩ := hp.isLocallyInjective (c t)
      have hmem : c ⁻¹' U ∈ 𝓝 t := hc.continuousAt.preimage_mem_nhds (hUopen.mem_nhds hctU)
      refine Filter.mem_of_superset hmem ?_
      intro s hs
      have heq := hUinj hs hctU ((hpy s).trans (hpy t).symm)
      exact heq.trans ht
  have hmem1 : t₁ ∈ {t : ℝ | c t = g₀} := rfl
  rcases isClopen_iff.mp hclopen with hemp | hall
  · exfalso; rw [hemp] at hmem1; exact hmem1
  · have hmem2 : t₂ ∈ {t : ℝ | c t = g₀} := by rw [hall]; trivial
    exact hmem2.symm

end Y3MO103213

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103213.main) := by
  intro hmain
  obtain ⟨G, tG, p, hp, ψ, hψ⟩ :=
    hmain Y3MO103213.XBase ℝ Y3MO103213.fMap
      Y3MO103213.fMap_continuous Y3MO103213.fMap_isOpenMap Y3MO103213.fMap_surjective
      Y3MO103213.fMap_fiber_pathConnected
      Y3MO103213.ESpace Y3MO103213.piMap
      Y3MO103213.piMap_isLocalHomeomorph Y3MO103213.fiber_trivial
  letI : TopologicalSpace G := tG
  -- Concrete points a = (1 + I)/√2 and b = (1 - I)/√2
  let a : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)
  let b : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 - Complex.I)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have ha_norm : ‖a‖ = 1 := by
    simp only [a, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsq2_pos.le]
    have h1 : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    rw [h1, inv_mul_cancel₀ hsq2_pos.ne']
  have hb_norm : ‖b‖ = 1 := by
    simp only [b, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsq2_pos.le]
    have h1 : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    rw [h1, inv_mul_cancel₀ hsq2_pos.ne']
  have ha_sq : a ^ 2 = Complex.I := by
    simp only [a, mul_pow, inv_pow, hsq2_sq]
    have h1 : ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; simp [Complex.I_sq]
    rw [h1]; ring
  have hb_sq : b ^ 2 = -Complex.I := by
    simp only [b, mul_pow, inv_pow, hsq2_sq]
    have h1 : ((1 : ℂ) - Complex.I) ^ 2 = -2 * Complex.I := by ring_nf; simp [Complex.I_sq]; ring
    rw [h1]; ring
  have hI_ne1 : Complex.I ≠ 1 := fun h => by have := congrArg Complex.im h; simp at this
  have hI_nem1 : Complex.I ≠ -1 := fun h => by have := congrArg Complex.im h; simp at this
  have hmI_ne1 : -Complex.I ≠ 1 := fun h => by have := congrArg Complex.im h; simp at this
  have hmI_nem1 : -Complex.I ≠ -1 := fun h => by have := congrArg Complex.im h; simp at this
  let ea : ℝ → Y3MO103213.ESpace := fun y =>
    ⟨(y, a), ha_norm, fun _ => by rw [ha_sq]; exact hI_nem1, fun _ => by rw [ha_sq]; exact hI_ne1⟩
  let eb : ℝ → Y3MO103213.ESpace := fun y =>
    ⟨(y, b), hb_norm, fun _ => by rw [hb_sq]; exact hmI_nem1, fun _ => by rw [hb_sq]; exact hmI_ne1⟩
  -- Step 1: over y = 0, ea 0 and eb 0 lie in the connected arc {Re w > 0}, so same G-coordinate!
  let c0 : ℝ → Y3MO103213.ESpace := fun t =>
    ⟨(0, Y3MO103213.arcParam 1 t), by
      refine ⟨Y3MO103213.norm_arcParam norm_one t, ?_, fun h => absurd rfl h⟩
      intro _
      simpa using Y3MO103213.sq_ne_neg_sq_of_re_pos norm_one
        (Y3MO103213.norm_arcParam norm_one t) (Y3MO103213.arcParam_re_pos norm_one t)⟩
  have hc0_cont : Continuous (fun t => (ψ (c0 t)).1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp (ψ.continuous.comp
      (Continuous.subtype_mk (continuous_const.prodMk (Y3MO103213.arcParam_continuous 1)) _)))
  have hc0_fib : ∀ t, p (ψ (c0 t)).1.2 = 0 := fun t => (ψ (c0 t)).2.symm.trans (by rw [hψ]; rfl)
  have h0_eq : (ψ (ea 0)).1.2 = (ψ (eb 0)).1.2 := by
    have ha_eq : c0 1 = ea 0 := by
      apply Subtype.ext; apply Prod.ext; · rfl
      simp only [c0, ea, Y3MO103213.arcParam, a, mul_one, Complex.ofReal_one, one_mul]
      have h1 : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num
      rw [h1]
    have hb_eq : c0 (-1) = eb 0 := by
      apply Subtype.ext; apply Prod.ext; · rfl
      simp only [c0, eb, Y3MO103213.arcParam, b, mul_one, Complex.ofReal_neg, Complex.ofReal_one,
        neg_one_mul, ← sub_eq_add_neg]
      have h1 : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num
      rw [h1]
    rw [← ha_eq, ← hb_eq]
    exact Y3MO103213.const_of_localHomeomorph_fiber hp 0 _ hc0_cont hc0_fib 1 (-1)
  -- Step 2: By local injectivity of p at g₀ = (ψ (ea 0)).1.2, for small y > 0, (ψ (ea y)).1.2 = (ψ (eb y)).1.2
  let g₀ : G := (ψ (ea 0)).1.2
  obtain ⟨U, hUopen, hg₀U, hUinj⟩ := hp.isLocallyInjective g₀
  have hea_cont : Continuous (fun y => (ψ (ea y)).1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp (ψ.continuous.comp
      (Continuous.subtype_mk (continuous_id.prodMk continuous_const) _)))
  have heb_cont : Continuous (fun y => (ψ (eb y)).1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp (ψ.continuous.comp
      (Continuous.subtype_mk (continuous_id.prodMk continuous_const) _)))
  have hUa : (fun y => (ψ (ea y)).1.2) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hea_cont.continuousAt.preimage_mem_nhds (hUopen.mem_nhds hg₀U)
  have hUb : (fun y => (ψ (eb y)).1.2) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    heb_cont.continuousAt.preimage_mem_nhds (hUopen.mem_nhds (h0_eq ▸ hg₀U))
  obtain ⟨ε, hεpos, hεball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hUa hUb)
  let y : ℝ := ε / 2
  have hy_ne : y ≠ 0 := by positivity
  have hy_mem : y ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
    simp only [y]
    linarith
  obtain ⟨hyUa, hyUb⟩ := hεball hy_mem
  have hpa : p (ψ (ea y)).1.2 = y := (ψ (ea y)).2.symm.trans (by rw [hψ]; rfl)
  have hpb : p (ψ (eb y)).1.2 = y := (ψ (eb y)).2.symm.trans (by rw [hψ]; rfl)
  have hy_eq : (ψ (ea y)).1.2 = (ψ (eb y)).1.2 := hUinj hyUa hyUb (hpa.trans hpb.symm)
  -- Step 3: Over y ≠ 0, upper arc connects (y, I) to ea y, lower arc connects (y, -I) to eb y!
  let cU : ℝ → Y3MO103213.ESpace := fun t =>
    ⟨(y, Y3MO103213.arcParam Complex.I t), by
      refine ⟨Y3MO103213.norm_arcParam Complex.norm_I t, fun h => absurd h hy_ne, ?_⟩
      intro _
      have hne := Y3MO103213.sq_ne_neg_sq_of_re_pos Complex.norm_I
        (Y3MO103213.norm_arcParam Complex.norm_I t) (Y3MO103213.arcParam_re_pos Complex.norm_I t)
      simpa [Complex.I_sq] using hne⟩
  let cL : ℝ → Y3MO103213.ESpace := fun t =>
    ⟨(y, Y3MO103213.arcParam (-Complex.I) t), by
      have hnmI : ‖-Complex.I‖ = 1 := by simp
      refine ⟨Y3MO103213.norm_arcParam hnmI t, fun h => absurd h hy_ne, ?_⟩
      intro _
      have hne := Y3MO103213.sq_ne_neg_sq_of_re_pos hnmI
        (Y3MO103213.norm_arcParam hnmI t) (Y3MO103213.arcParam_re_pos hnmI t)
      simpa [Complex.I_sq] using hne⟩
  have hcU_cont : Continuous (fun t => (ψ (cU t)).1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp (ψ.continuous.comp
      (Continuous.subtype_mk (continuous_const.prodMk (Y3MO103213.arcParam_continuous Complex.I)) _)))
  have hcL_cont : Continuous (fun t => (ψ (cL t)).1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp (ψ.continuous.comp
      (Continuous.subtype_mk (continuous_const.prodMk (Y3MO103213.arcParam_continuous (-Complex.I))) _)))
  have hcU_fib : ∀ t, p (ψ (cU t)).1.2 = y := fun t => (ψ (cU t)).2.symm.trans (by rw [hψ]; rfl)
  have hcL_fib : ∀ t, p (ψ (cL t)).1.2 = y := fun t => (ψ (cL t)).2.symm.trans (by rw [hψ]; rfl)
  have hcU_a : cU (-1) = ea y := by
    apply Subtype.ext; apply Prod.ext; · rfl
    simp only [cU, ea, Y3MO103213.arcParam, a, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
      ← sub_eq_add_neg]
    have h1 : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    rw [h1]
    have h2 : ((1 : ℂ) - Complex.I) * Complex.I = 1 + Complex.I := by
      ring_nf; simp [Complex.I_sq]; ring
    rw [h2]
  have hcL_b : cL 1 = eb y := by
    apply Subtype.ext; apply Prod.ext; · rfl
    simp only [cL, eb, Y3MO103213.arcParam, b, Complex.ofReal_one, one_mul]
    have h1 : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    rw [h1]
    have h2 : ((1 : ℂ) + Complex.I) * (-Complex.I) = 1 - Complex.I := by
      ring_nf; simp [Complex.I_sq]; ring
    rw [h2]
  have hU_eq : (ψ (cU 0)).1.2 = (ψ (ea y)).1.2 := by
    rw [← hcU_a]
    exact Y3MO103213.const_of_localHomeomorph_fiber hp y _ hcU_cont hcU_fib 0 (-1)
  have hL_eq : (ψ (cL 0)).1.2 = (ψ (eb y)).1.2 := by
    rw [← hcL_b]
    exact Y3MO103213.const_of_localHomeomorph_fiber hp y _ hcL_cont hcL_fib 0 1
  -- Now ψ (cU 0) = ψ (cL 0), contradicting injectivity of ψ!
  have hpi_eq : Y3MO103213.piMap (cU 0) = Y3MO103213.piMap (cL 0) := by
    apply Subtype.ext; apply Prod.ext; · rfl
    simp [Y3MO103213.piMap, cU, cL, Y3MO103213.arcParam]
  have hψ_eq : ψ (cU 0) = ψ (cL 0) := by
    apply Subtype.ext; apply Prod.ext
    · rw [hψ, hψ, hpi_eq]
    · exact hU_eq.trans (hy_eq.trans hL_eq.symm)
  have hc_eq : cU 0 = cL 0 := ψ.injective hψ_eq
  have hval := congrArg (fun e : Y3MO103213.ESpace => e.1.2.im) hc_eq
  simp [cU, cL, Y3MO103213.arcParam] at hval
  linarith
