import OMAStatements.S_mo_467688
import Mathlib

namespace OMA.W203
open OMA.S_mo_467688

lemma gain_bounds {c k y : ℝ} (hc : 0 ≤ c) (hk : 0 < k) (hy : 0 ≤ y) :
    0 ≤ gain c k y ∧ gain c k y < 1 := by
  have h1 : 1 ≤ 1 + c * y := by nlinarith
  have hp : 0 < (1 + c * y) ^ (-k) := Real.rpow_pos_of_pos (by linarith) _
  have hle : (1 + c * y) ^ (-k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  unfold gain; constructor <;> linarith

lemma den_pos {d g c k y : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c) (hk : 0 < k)
    (hy : 0 ≤ y) : 0 < d + g * gain c k y := by
  have := (gain_bounds hc hk hy).1; nlinarith

lemma gain_deriv {c k y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) :
    HasDerivAt (gain c k) (c * k * (1 + c * y) ^ (-k - 1)) y := by
  have h1 : 0 < 1 + c * y := by nlinarith
  have hb : HasDerivAt (fun y => 1 + c * y) c y := by
    simpa using ((hasDerivAt_id y).const_mul c).const_add 1
  have := (hb.rpow_const (p := -k) (Or.inl h1.ne')).const_sub 1
  show HasDerivAt (fun x => 1 - (1 + c * x) ^ (-k)) _ y
  exact this.congr_deriv (by ring)

lemma score_deriv {a d g c k y : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c) (hk : 0 < k)
    (hy : 0 ≤ y) : HasDerivAt (score a d g c k)
      (-(S_mo_467688.residual a d g c k y) / (d + g * gain c k y) ^ 2) y := by
  have hD := den_pos (d := d) (g := g) hd hg hc hk hy
  have hG := gain_deriv (k := k) hc hy
  have h := ((hG.const_mul a).div ((hG.const_mul g).const_add d) hD.ne').sub (hasDerivAt_id y)
  show HasDerivAt (fun y => a * gain c k y / (d + g * gain c k y) - y) _ y
  refine h.congr_deriv ?_
  unfold S_mo_467688.residual
  field_simp
  ring

lemma residual_strict {a d g c k x y : ℝ} (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 < c)
    (hk : 0 < k) (hy : 0 ≤ y) (hxy : y < x) : S_mo_467688.residual a d g c k y < S_mo_467688.residual a d g c k x := by
  have hx : 0 ≤ x := by linarith
  have hy1 : 0 < 1 + c * y := by nlinarith
  have hlt : 1 + c * y < 1 + c * x := by nlinarith
  have e1 : (1 + c * x) ^ (-k) ≤ (1 + c * y) ^ (-k) :=
    Real.rpow_le_rpow_of_nonpos hy1 hlt.le (by linarith)
  have e2 : (1 + c * x) ^ (-k - 1) < (1 + c * y) ^ (-k - 1) :=
    Real.rpow_lt_rpow_of_neg hy1 hlt (by linarith)
  have gy := gain_bounds hc.le hk hy
  have hgle : gain c k y ≤ gain c k x := by unfold gain; linarith
  have hDy := den_pos (d := d) (g := g) hd hg hc.le hk hy
  have hDle : d + g * gain c k y ≤ d + g * gain c k x := by nlinarith
  have hadck : 0 < a * d * c * k := by positivity
  unfold S_mo_467688.residual
  nlinarith [mul_lt_mul_of_pos_left e2 hadck]

lemma residual_zero (a d g c k : ℝ) : S_mo_467688.residual a d g c k 0 = d ^ 2 - a * d * c * k := by
  unfold S_mo_467688.residual gain; simp

lemma residual_cont {a d g c k : ℝ} (hc : 0 ≤ c) :
    ContinuousOn (S_mo_467688.residual a d g c k) (Set.Ici 0) := by
  have hb : ∀ x ∈ Set.Ici (0:ℝ), (1 + c * x) ≠ 0 ∨ 0 ≤ (-k) := fun x hx => by
    left; have : (0:ℝ) ≤ x := hx; nlinarith
  have hb2 : ∀ x ∈ Set.Ici (0:ℝ), (1 + c * x) ≠ 0 ∨ 0 ≤ (-k - 1) := fun x hx => by
    left; have : (0:ℝ) ≤ x := hx; nlinarith
  have h1 : ContinuousOn (fun x : ℝ => 1 + c * x) (Set.Ici 0) := by fun_prop
  have hr1 := h1.rpow_const hb
  have hr2 := h1.rpow_const hb2
  unfold S_mo_467688.residual gain
  exact ((continuousOn_const.add (continuousOn_const.mul
    (continuousOn_const.sub hr1))).pow 2).sub (continuousOn_const.mul hr2)

lemma residual_big {a d g c k : ℝ} (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 < c)
    (hk : 0 < k) : 0 < S_mo_467688.residual a d g c k (a * k / d) := by
  have hx : 0 ≤ a * k / d := by positivity
  have hcx : c * (a * k / d) = a * c * k / d := by field_simp
  have h1 : 1 ≤ 1 + c * (a * k / d) := by nlinarith
  have e1 : (1 + c * (a * k / d)) ^ (-k - 1) ≤ (1 + c * (a * k / d)) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  rw [Real.rpow_neg_one] at e1
  have hD := den_pos (d := d) (g := g) hd hg hc.le hk hx
  have hgain := (gain_bounds hc.le hk hx).1
  have hpos : 0 < 1 + a * c * k / d := by positivity
  have key : a * d * c * k * (1 + c * (a * k / d))⁻¹ < d ^ 2 := by
    rw [hcx, ← div_eq_mul_inv, div_lt_iff₀ hpos]
    field_simp
    nlinarith [mul_pos (mul_pos ha hc) hk]
  have hadck : 0 < a * d * c * k := by positivity
  have hsq : d ^ 2 ≤ (d + g * gain c k (a * k / d)) ^ 2 := by nlinarith [mul_nonneg hg hgain]
  unfold S_mo_467688.residual
  nlinarith [mul_le_mul_of_nonneg_left e1 hadck.le]

end OMA.W203


namespace OMA.W203
open OMA.S_mo_467688

lemma residual_c0 (a d g k x : ℝ) : S_mo_467688.residual a d g 0 k x = d ^ 2 := by
  unfold S_mo_467688.residual gain; simp

lemma part1 {a d g c k : ℝ} (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c) (hk : 0 < k)
    (x : ℝ) (hx : 0 < x) :
    (∀ y > 0, score a d g c k y ≤ score a d g c k x) ↔ S_mo_467688.residual a d g c k x = 0 := by
  have hder := score_deriv (a := a) (d := d) (g := g) (k := k) hd hg hc hk hx.le
  have hD := den_pos (d := d) (g := g) hd hg hc hk hx.le
  constructor
  · intro h
    have hmax : IsLocalMax (score a d g c k) x := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using h y hy
    have := hmax.hasDerivAt_eq_zero hder
    rw [div_eq_zero_iff, neg_eq_zero] at this
    rcases this with h1 | h1
    · exact h1
    · exact absurd h1 (pow_ne_zero 2 hD.ne')
  · intro hR y hy
    rcases hc.eq_or_lt with h0 | hcpos
    · subst h0; rw [residual_c0] at hR; nlinarith
    have hcont : ∀ s ⊆ Set.Ioi (0:ℝ), ContinuousOn (score a d g c k) s := fun s hs z hz =>
      (score_deriv (a := a) (d := d) (g := g) (k := k) hd hg hc hk
        (le_of_lt (hs hz))).continuousAt.continuousWithinAt
    have hdiff : ∀ s ⊆ Set.Ioi (0:ℝ), DifferentiableOn ℝ (score a d g c k) s := fun s hs z hz =>
      (score_deriv (a := a) (d := d) (g := g) (k := k) hd hg hc hk
        (le_of_lt (hs hz))).differentiableAt.differentiableWithinAt
    rcases lt_trichotomy y x with hyx | hyx | hyx
    · have hsub : Set.Icc y x ⊆ Set.Ioi 0 := fun z hz => lt_of_lt_of_le hy hz.1
      have hm : MonotoneOn (score a d g c k) (Set.Icc y x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc y x) (hcont _ hsub)
          (hdiff _ (interior_subset.trans hsub))
        intro z hz
        rw [interior_Icc] at hz
        have hz0 : 0 ≤ z := by linarith [hz.1]
        rw [(score_deriv (a := a) (d := d) (g := g) (k := k) hd hg hc hk hz0).deriv]
        have := residual_strict (a := a) (d := d) (g := g) (k := k) ha hd hg hcpos hk hz0 hz.2
        apply div_nonneg _ (sq_nonneg _)
        linarith
      exact hm ⟨le_refl y, hyx.le⟩ ⟨hyx.le, le_refl x⟩ hyx.le
    · rw [hyx]
    · have hsub : Set.Icc x y ⊆ Set.Ioi 0 := fun z hz => lt_of_lt_of_le hx hz.1
      have hm : AntitoneOn (score a d g c k) (Set.Icc x y) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc x y) (hcont _ hsub)
          (hdiff _ (interior_subset.trans hsub))
        intro z hz
        rw [interior_Icc] at hz
        rw [(score_deriv (a := a) (d := d) (g := g) (k := k) hd hg hc hk
          (by linarith [hz.1])).deriv]
        have := residual_strict (a := a) (d := d) (g := g) (k := k) ha hd hg hcpos hk hx.le hz.1
        apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
        linarith
      exact hm ⟨le_refl x, hyx.le⟩ ⟨hyx.le, le_refl y⟩ hyx.le

lemma part2 {a d g c k : ℝ} (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c) (hk : 0 < k) :
    (∃! x : ℝ, 0 < x ∧ S_mo_467688.residual a d g c k x = 0) ↔ d < a * c * k := by
  rcases hc.eq_or_lt with h0 | hcpos
  · subst h0
    simp only [residual_c0, mul_zero, zero_mul]
    constructor
    · rintro ⟨x, ⟨-, hx⟩, -⟩; nlinarith
    · intro h; linarith
  have h0 := residual_zero a d g c k
  constructor
  · rintro ⟨x, ⟨hx, hR⟩, -⟩
    have := residual_strict (a := a) (d := d) (g := g) (k := k) ha hd hg hcpos hk le_rfl hx
    rw [h0, hR] at this
    nlinarith
  · intro h
    have hneg : S_mo_467688.residual a d g c k 0 < 0 := by rw [h0]; nlinarith
    have hbig := residual_big (g := g) ha hd hg hcpos hk
    have hX : 0 ≤ a * k / d := by positivity
    have hcont := (residual_cont (a := a) (d := d) (g := g) (k := k) hc).mono
      (Set.Icc_subset_Ici_self : Set.Icc 0 (a * k / d) ⊆ Set.Ici 0)
    obtain ⟨x, hx, hRx⟩ := intermediate_value_Ioo hX hcont ⟨hneg, hbig⟩
    refine ⟨x, ⟨hx.1, hRx⟩, ?_⟩
    rintro y ⟨hy, hRy⟩
    rcases lt_trichotomy y x with h1 | h1 | h1
    · have := residual_strict (a := a) (d := d) (g := g) (k := k) ha hd hg hcpos hk hy.le h1
      linarith
    · exact h1
    · have := residual_strict (a := a) (d := d) (g := g) (k := k) ha hd hg hcpos hk hx.1.le h1
      linarith

lemma part3 {a d g c : ℝ} (hc : 0 < c) (x : ℝ) (hx : 0 < x) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, t ^ 4 * (1 + c * x) = 1 ∧
      S_mo_467688.residual a d g c (1 / 4) x = (d + g * (1 - t)) ^ 2 - a * d * c / 4 * t ^ 5 ∧
      S_mo_467688.residual a d g c 4 x =
        (d + g * (1 - t ^ 16)) ^ 2 - a * d * c * 4 * t ^ 20 := by
  have hb : 1 < 1 + c * x := by nlinarith
  have hb0 : 0 < 1 + c * x := by linarith
  set t := (1 + c * x) ^ (-(1 / 4 : ℝ)) with ht
  have tpow : ∀ n : ℕ, t ^ n = (1 + c * x) ^ (-(1 / 4 : ℝ) * n) := fun n => by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
  refine ⟨t, ⟨Real.rpow_pos_of_pos hb0 _, Real.rpow_lt_one_of_one_lt_of_neg hb (by norm_num)⟩,
    ?_, ?_, ?_⟩
  · rw [tpow 4]; norm_num
    rw [Real.rpow_neg_one]; field_simp
  · unfold S_mo_467688.residual gain
    rw [tpow 5, ← ht]; norm_num; left; ring
  · unfold S_mo_467688.residual gain
    rw [tpow 16, tpow 20]; norm_num

end OMA.W203

theorem OMA.solution : type_of% @OMA.S_mo_467688.main := by
  intro a d g c k ha hd hg hc hk
  exact ⟨OMA.W203.part1 ha hd hg hc hk, OMA.W203.part2 ha hd hg hc hk,
    fun hc' x hx => OMA.W203.part3 hc' x hx⟩

