import OMAStatements.S_mo_355770
import Mathlib

namespace OMA.W276e

open Set MeasureTheory

noncomputable def fm (z : ℂ) : ℂ := (z + 1 / 2) / (1 + z / 2)
noncomputable def fi (z : ℂ) : ℂ := (z - 1 / 2) / (1 - z / 2)

theorem nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem inD {z : ℂ} : z ∈ OMA.S_mo_355770.D ↔ z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  simp only [OMA.S_mo_355770.D, Metric.mem_closedBall, dist_zero_right]
  rw [← nsq]
  constructor
  · intro h; nlinarith [norm_nonneg z]
  · intro h; nlinarith [norm_nonneg z]

theorem den1 {z : ℂ} (hz : z ∈ OMA.S_mo_355770.D) : 1 + z / 2 ≠ 0 := by
  intro h
  have : z = -2 := by linear_combination 2 * h
  rw [inD, this] at hz
  norm_num at hz

theorem den2 {z : ℂ} (hz : z ∈ OMA.S_mo_355770.D) : 1 - z / 2 ≠ 0 := by
  intro h
  have : z = 2 := by linear_combination -2 * h
  rw [inD, this] at hz
  norm_num at hz

theorem normle {a b : ℂ} (hb : b ≠ 0) (h : a.re ^ 2 + a.im ^ 2 ≤ b.re ^ 2 + b.im ^ 2) :
    a / b ∈ OMA.S_mo_355770.D := by
  simp only [OMA.S_mo_355770.D, Metric.mem_closedBall, dist_zero_right, norm_div]
  rw [div_le_one (norm_pos_iff.2 hb)]
  rw [← nsq, ← nsq] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem fm_maps : MapsTo fm OMA.S_mo_355770.D OMA.S_mo_355770.D := by
  intro z hz
  apply normle (den1 hz)
  have := inD.1 hz
  simp
  nlinarith

theorem fi_maps : MapsTo fi OMA.S_mo_355770.D OMA.S_mo_355770.D := by
  intro z hz
  apply normle (den2 hz)
  have := inD.1 hz
  simp
  nlinarith

theorem fi_fm {z : ℂ} (hz : z ∈ OMA.S_mo_355770.D) : fi (fm z) = z := by
  have h1 := den1 hz
  have h2 := den2 (fm_maps hz)
  unfold fi
  rw [div_eq_iff h2]
  unfold fm
  have h1' : (2 + z) ≠ 0 := by intro h; apply h1; linear_combination h / 2
  field_simp
  ring

theorem fm_fi {z : ℂ} (hz : z ∈ OMA.S_mo_355770.D) : fm (fi z) = z := by
  have h1 := den2 hz
  have h2 := den1 (fi_maps hz)
  unfold fm
  rw [div_eq_iff h2]
  unfold fi
  have h1' : (2 - z) ≠ 0 := by intro h; apply h1; linear_combination h / 2
  field_simp
  ring

theorem fm_smooth : ContDiffOn ℝ ⊤ fm OMA.S_mo_355770.D := by
  have : ContDiffOn ℂ ⊤ fm OMA.S_mo_355770.D := by
    unfold fm
    fun_prop (disch := (intro z hz; exact den1 hz))
  exact this.restrict_scalars ℝ

theorem fi_smooth : ContDiffOn ℝ ⊤ fi OMA.S_mo_355770.D := by
  have : ContDiffOn ℂ ⊤ fi OMA.S_mo_355770.D := by
    unfold fi
    fun_prop (disch := (intro z hz; exact den2 hz))
  exact this.restrict_scalars ℝ

theorem fm_diffeo : OMA.S_mo_355770.IsDiffeoDisk fm := by
  refine ⟨fm_maps, ?_, ?_, fm_smooth, fi, fi_maps, fun x hx => fi_fm hx,
    fun y hy => fm_fi hy, fi_smooth⟩
  · intro x hx y hy hxy
    rw [← fi_fm hx, ← fi_fm hy, hxy]
  · intro y hy
    exact ⟨fi y, fi_maps hy, fm_fi hy⟩

theorem re_key {x : ℂ} (hx : x ∈ OMA.S_mo_355770.D) (hneg : (fm x).re < 0) : x.re < -2 / 5 := by
  have hD := inD.1 hx
  have hd := den1 hx
  set w := fm x with hw
  have e : w * (1 + x / 2) = x + 1 / 2 := by
    rw [hw]; unfold fm; rw [div_mul_cancel₀ _ hd]
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp at e1 e2
  have hdpos : 0 < 1 + x.re / 2 := by nlinarith
  have hpos : 0 < (1 + x.re / 2) ^ 2 + (x.im / 2) ^ 2 := by positivity
  have hN : (x.re + 1 / 2) * (1 + x.re / 2) + (x.im / 2) * x.im =
      w.re * ((1 + x.re / 2) ^ 2 + (x.im / 2) ^ 2) := by
    linear_combination (-(1 + x.re / 2)) * e1 + (-(x.im / 2)) * e2
  have : w.re * ((1 + x.re / 2) ^ 2 + (x.im / 2) ^ 2) < 0 := mul_neg_of_neg_of_pos hneg hpos
  nlinarith

def Rt : Set ℂ := {z | 0 < z.re} ∩ OMA.S_mo_355770.D
def Lt : Set ℂ := {z | z.re < 0} ∩ OMA.S_mo_355770.D
def Tl : Set ℂ := {z | z.re < -2 / 5} ∩ OMA.S_mo_355770.D
def Tr : Set ℂ := {z | 2 / 5 < z.re} ∩ OMA.S_mo_355770.D

theorem measD : MeasurableSet OMA.S_mo_355770.D := Metric.isClosed_closedBall.measurableSet

theorem meas_re_lt (c : ℝ) : MeasurableSet {z : ℂ | z.re < c} :=
  (isOpen_lt Complex.continuous_re continuous_const).measurableSet

theorem meas_lt_re (c : ℝ) : MeasurableSet {z : ℂ | c < z.re} :=
  (isOpen_lt continuous_const Complex.continuous_re).measurableSet

theorem neg_Tl : -Tl = Tr := by
  ext z
  simp only [Tl, Tr, Set.mem_neg, Set.mem_inter_iff, Set.mem_setOf_eq, inD, Complex.neg_re,
    Complex.neg_im]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by nlinarith⟩

theorem neg_Lt : -Lt = Rt := by
  ext z
  simp only [Lt, Rt, Set.mem_neg, Set.mem_inter_iff, Set.mem_setOf_eq, inD, Complex.neg_re,
    Complex.neg_im]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by nlinarith⟩

theorem Tr_lt : volume Tr < volume Rt := by
  let B := Metric.ball ((1 / 5 : ℝ) : ℂ) (1 / 10)
  have hB : 0 < volume B := Metric.measure_ball_pos _ _ (by norm_num)
  have hBmem : ∀ z ∈ B, 1 / 10 < z.re ∧ z.re < 3 / 10 ∧ z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    intro z hz
    simp only [B, Metric.mem_ball, dist_eq_norm] at hz
    have h2 : ‖z - ((1 / 5 : ℝ) : ℂ)‖ ^ 2 < (1 / 10) ^ 2 := by
      have := norm_nonneg (z - ((1 / 5 : ℝ) : ℂ))
      nlinarith
    rw [nsq] at h2
    simp at h2
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1 / 5)]
  have hdisj : Disjoint Tr B := by
    rw [Set.disjoint_left]
    intro z hz hzB
    have := (hBmem z hzB).2.1
    have := hz.1
    simp only [Set.mem_setOf_eq] at this
    linarith
  have hsub : Tr ∪ B ⊆ Rt := by
    rintro z (hz | hz)
    · exact ⟨by have := hz.1; simp only [Set.mem_setOf_eq] at this ⊢; linarith, hz.2⟩
    · obtain ⟨h1, -, h3⟩ := hBmem z hz
      exact ⟨by simp only [Set.mem_setOf_eq]; linarith, inD.2 h3⟩
  have hfin : volume Tr ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) ?_)
    exact (isCompact_closedBall (0 : ℂ) 1).measure_lt_top
  calc volume Tr < volume Tr + volume B := ENNReal.lt_add_right hfin hB.ne'
    _ = volume (Tr ∪ B) := (measure_union hdisj Metric.isOpen_ball.measurableSet).symm
    _ ≤ volume Rt := measure_mono hsub

theorem Tl_lt : volume Tl < volume Lt := by
  rw [← Measure.measure_neg (μ := volume) (A := Tl), ← Measure.measure_neg (μ := volume) (A := Lt),
    neg_Tl, neg_Lt]
  exact Tr_lt

theorem S_preconn : IsPreconnected (OMA.S_mo_355770.D ∩ {z : ℂ | z ≠ -1 / 2}) := by
  let S1 := {z : ℂ | 0 ≤ z.im} ∩ OMA.S_mo_355770.D ∩ {z : ℂ | z ≠ -1 / 2}
  let S2 := {z : ℂ | z.im ≤ 0} ∩ OMA.S_mo_355770.D ∩ {z : ℂ | z ≠ -1 / 2}
  have heq : OMA.S_mo_355770.D ∩ {z : ℂ | z ≠ -1 / 2} = S1 ∪ S2 := by
    ext z
    simp only [S1, S2, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total 0 z.im with h | h
      · exact Or.inl ⟨⟨h, h1⟩, h2⟩
      · exact Or.inr ⟨⟨h, h1⟩, h2⟩
    · rintro (⟨⟨_, h1⟩, h2⟩ | ⟨⟨_, h1⟩, h2⟩) <;> exact ⟨h1, h2⟩
  have hconv : Convex ℝ OMA.S_mo_355770.D := convex_closedBall 0 1
  have star : ∀ (c : ℝ), (c = 1 ∨ c = -1) →
      StarConvex ℝ ((c / 2 : ℝ) * Complex.I) ({z : ℂ | 0 ≤ c * z.im} ∩ OMA.S_mo_355770.D ∩ {z : ℂ | z ≠ -1 / 2}) := by
    intro c hc
    have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
    have hcD : ((c / 2 : ℝ) * Complex.I) ∈ OMA.S_mo_355770.D := by
      rw [inD]; rcases hc with rfl | rfl <;> simp <;> norm_num
    intro y hy a b ha hb hab
    obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
    simp only [Set.mem_setOf_eq] at hy1
    refine ⟨⟨?_, hconv hcD hy2 ha hb hab⟩, ?_⟩
    · simp only [Set.mem_setOf_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith [mul_nonneg hb hy1]
    · intro hmem
      have him := congrArg (fun w : ℂ => c * w.im) hmem
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
      norm_num at him
      rcases him with hc0 | him
      · rw [hc0] at hc2; norm_num at hc2
      have k : c * (a * (c / 2) + b * y.im) = 0 := by rw [him, mul_zero]
      have k2 : a / 2 + b * (c * y.im) = 0 := by linear_combination k - (a / 2) * hc2
      have ha0 : a = 0 := by nlinarith [mul_nonneg hb hy1]
      have hb1 : b = 1 := by linarith
      exact hy3 (by rw [← hmem, ha0, hb1]; simp)
  have hmem : ∀ (c : ℝ), (c = 1 ∨ c = -1) →
      ((c / 2 : ℝ) * Complex.I) ∈ ({z : ℂ | 0 ≤ c * z.im} ∩ OMA.S_mo_355770.D ∩ {z : ℂ | z ≠ -1 / 2}) := by
    intro c hc
    have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Set.mem_setOf_eq]; simp; nlinarith
    · rw [inD]; rcases hc with rfl | rfl <;> simp <;> norm_num
    · intro h
      have := congrArg Complex.re h
      norm_num at this
  have p1 := ((star 1 (Or.inl rfl)).isPathConnected (hmem 1 (Or.inl rfl))).isConnected.isPreconnected
  have p2 := ((star (-1) (Or.inr rfl)).isPathConnected (hmem (-1) (Or.inr rfl))).isConnected.isPreconnected
  have e1 : {z : ℂ | 0 ≤ (1 : ℝ) * z.im} = {z : ℂ | 0 ≤ z.im} := by ext; simp
  have e2 : {z : ℂ | 0 ≤ (-1 : ℝ) * z.im} = {z : ℂ | z.im ≤ 0} := by ext; simp
  rw [e1] at p1
  rw [e2] at p2
  rw [heq]
  have h1D : (1 : ℂ) ∈ OMA.S_mo_355770.D := by rw [inD]; simp
  have h1ne : (1 : ℂ) ∈ {z : ℂ | z ≠ -1 / 2} := by
    intro h; have := congrArg Complex.re h; norm_num at this
  exact IsPreconnected.union 1 ⟨⟨by simp, h1D⟩, h1ne⟩ ⟨⟨by simp, h1D⟩, h1ne⟩ p1 p2

end OMA.W276e

open Set MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355770.main) := by
  intro hmain
  obtain ⟨h, hh, ⟨-, ginj, -⟩, hap⟩ := hmain OMA.W276e.fm OMA.W276e.fm_diffeo
  set S := OMA.S_mo_355770.D ∩ {z : ℂ | z ≠ -1 / 2} with hS
  have x0D : (-1 / 2 : ℂ) ∈ OMA.S_mo_355770.D := by rw [OMA.W276e.inD]; norm_num
  have fm0 : OMA.W276e.fm (-1 / 2) = 0 := by unfold OMA.W276e.fm; norm_num
  have hne : ∀ x ∈ S, h x ≠ 0 := by
    intro x hx h0
    apply hx.2
    apply ginj hx.1 x0D
    simp only [h0, fm0, smul_zero, zero_smul]
  have hcont : ContinuousOn h S := hh.continuousOn.mono Set.inter_subset_left
  have h1S : (1 : ℂ) ∈ S := by
    refine ⟨by rw [OMA.W276e.inD]; simp, ?_⟩
    intro h'; have := congrArg Complex.re h'; norm_num at this
  have hpc := OMA.W276e.S_preconn
  have sign : (∀ x ∈ S, 0 < h x) ∨ (∀ x ∈ S, h x < 0) := by
    rcases lt_or_gt_of_ne (hne 1 h1S) with hneg | hpos
    · right
      intro x hx
      by_contra hc
      have hx0 : 0 < h x := lt_of_le_of_ne (not_lt.1 hc) (hne x hx).symm
      obtain ⟨y, hy, hy0⟩ := hpc.intermediate_value h1S hx hcont ⟨hneg.le, hx0.le⟩
      exact hne y hy hy0
    · left
      intro x hx
      by_contra hc
      have hx0 : h x < 0 := lt_of_le_of_ne (not_lt.1 hc) (hne x hx)
      obtain ⟨y, hy, hy0⟩ := hpc.intermediate_value hx h1S hcont ⟨hx0.le, hpos.le⟩
      exact hne y hy hy0
  have sub : ∀ A : Set ℂ, (0 : ℂ) ∉ A →
      (∀ x ∈ S, ((h x • OMA.W276e.fm x) ∈ A) → (OMA.W276e.fm x).re < 0) →
      OMA.S_mo_355770.D ∩ (fun x => h x • OMA.W276e.fm x) ⁻¹' A ⊆ OMA.W276e.Tl := by
    intro A h0A hA x ⟨hxD, hxA⟩
    by_cases hx0 : x = -1 / 2
    · exfalso
      apply h0A
      have : h x • OMA.W276e.fm x = 0 := by rw [hx0, fm0, smul_zero]
      rw [← this]; exact hxA
    · exact ⟨OMA.W276e.re_key hxD (hA x ⟨hxD, hx0⟩ hxA), hxD⟩
  have hLm : MeasurableSet OMA.W276e.Lt := (OMA.W276e.meas_re_lt 0).inter OMA.W276e.measD
  have hRm : MeasurableSet OMA.W276e.Rt := (OMA.W276e.meas_lt_re 0).inter OMA.W276e.measD
  have hLR : volume OMA.W276e.Rt = volume OMA.W276e.Lt := by
    rw [← OMA.W276e.neg_Lt, Measure.measure_neg]
  rcases sign with hp | hn
  · have hsub := sub OMA.W276e.Lt (by
      intro h0; have := h0.1; simp only [Set.mem_setOf_eq, Complex.zero_re] at this
      exact lt_irrefl _ this) (by
      intro x hx hxA
      have hre := hxA.1
      simp only [Set.mem_setOf_eq, Complex.smul_re, smul_eq_mul] at hre
      have := hp x hx
      by_contra hc
      push_neg at hc
      nlinarith)
    have := hap OMA.W276e.Lt hLm Set.inter_subset_right
    have := (measure_mono hsub).trans_lt OMA.W276e.Tl_lt
    simp_all
  · have hsub := sub OMA.W276e.Rt (by
      intro h0; have := h0.1; simp only [Set.mem_setOf_eq, Complex.zero_re] at this
      exact lt_irrefl _ this) (by
      intro x hx hxA
      have hre := hxA.1
      simp only [Set.mem_setOf_eq, Complex.smul_re, smul_eq_mul] at hre
      have := hn x hx
      by_contra hc
      push_neg at hc
      nlinarith)
    have := hap OMA.W276e.Rt hRm Set.inter_subset_right
    have := (measure_mono hsub).trans_lt (hLR ▸ OMA.W276e.Tl_lt)
    simp_all

