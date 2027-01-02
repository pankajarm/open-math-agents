import OMAStatements.S_mo_443253_c2
import Mathlib

namespace P443253
open OMA.S_mo_443253_c2 MeasureTheory Filter Topology

variable {Ω : Set E} {α : ℝ}

lemma HB_cont {W : Type} [NormedAddCommGroup W] {M : ℝ} {g : E → W} (hα : 0 < α)
    (h : HolderBound Ω α M g) : ContinuousOn g Ω := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y => M * ‖y - x‖ ^ α) (𝓝[Ω] x) (𝓝 0) := by
    have : Continuous fun y : E => M * ‖y - x‖ ^ α :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const fun _ => Or.inr hα.le)
    have h2 := (this.tendsto x).mono_left (nhdsWithin_le_nhds (s := Ω))
    simpa [Real.zero_rpow hα.ne'] using h2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h.seminorm y hy x hx

lemma HB_mul {β δ N : ℝ} {B : E → E →L[ℝ] E} {G : E → E} (hδ : 0 ≤ δ)
    (hB : HolderBound Ω α β B) (hG : HolderBound Ω α N G) :
    HolderBound Ω α (2 * δ * β * N) (fun x => δ • B x (G x)) := by
  have hb := hB.nonneg
  have hn := hG.nonneg
  have h0 : 0 ≤ δ * (β * N) := by positivity
  refine ⟨by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hδ]
    have h1 : ‖B x (G x)‖ ≤ β * N :=
      ((B x).le_opNorm _).trans (mul_le_mul (hB.sup x hx) (hG.sup x hx) (norm_nonneg _) hb)
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ]
  · have e : δ • B x (G x) - δ • B y (G y) = δ • (B x (G x - G y) + (B x - B y) (G y)) := by
      rw [← smul_sub]; congr 1; simp
    have hr : 0 ≤ ‖x - y‖ ^ α := by positivity
    rw [e, norm_smul, Real.norm_of_nonneg hδ]
    have h1 : ‖B x (G x - G y)‖ ≤ β * (N * ‖x - y‖ ^ α) :=
      ((B x).le_opNorm _).trans (mul_le_mul (hB.sup x hx) (hG.seminorm x hx y hy) (norm_nonneg _) hb)
    have h2 : ‖(B x - B y) (G y)‖ ≤ β * ‖x - y‖ ^ α * N :=
      ((B x - B y).le_opNorm _).trans
        (mul_le_mul (hB.seminorm x hx y hy) (hG.sup y hy) (norm_nonneg _) (by positivity))
    have h3 := (norm_add_le (B x (G x - G y)) ((B x - B y) (G y))).trans (add_le_add h1 h2)
    calc _ ≤ δ * (β * (N * ‖x - y‖ ^ α) + β * ‖x - y‖ ^ α * N) := mul_le_mul_of_nonneg_left h3 hδ
      _ = _ := by ring

lemma intg (hΩ : IsOpen Ω) {φ : E → ℝ} (h1 : ContDiff ℝ 1 φ) (h2 : HasCompactSupport φ)
    (h3 : tsupport φ ⊆ Ω) {H : E → E} (hH : ContinuousOn H Ω) :
    IntegrableOn (fun x => fderiv ℝ φ x (H x)) Ω := by
  have hc : ContinuousOn (fun x => fderiv ℝ φ x (H x)) (tsupport φ) :=
    ((h1.continuous_fderiv one_ne_zero).continuousOn).clm_apply (hH.mono h3)
  have hi : IntegrableOn (fun x => fderiv ℝ φ x (H x)) (tsupport φ) := hc.integrableOn_compact h2
  have hs : Function.support (fun x => fderiv ℝ φ x (H x)) ⊆ tsupport φ := by
    intro x hx
    by_contra hn
    apply hx
    have : fderiv ℝ φ x = 0 := by
      by_contra h
      exact hn (support_fderiv_subset ℝ h)
    simp [this]
  exact ((integrableOn_iff_integrable_of_support_subset hs).1 hi).integrableOn

lemma sol_move (hΩ : IsOpen Ω) {A B : E → E →L[ℝ] E} {δ : ℝ} {f : E → ℝ} {v : E → ℝ} {G : E → E}
    (hA : ContinuousOn A Ω) (hB : ContinuousOn B Ω) (hG : ContinuousOn G Ω)
    (h : IsSol Ω (fun x => A x + δ • B x) f 0 v G) : IsSol Ω A f (fun x => δ • B x (G x)) v G := by
  refine ⟨h.grad, h.cont, h.boundary, fun φ h1 h2 h3 => ?_⟩
  have h4 := h.weak φ h1 h2 h3
  have i1 := intg hΩ h1 h2 h3 (hA.clm_apply hG)
  have i2 : IntegrableOn (fun x => fderiv ℝ φ x (δ • B x (G x))) Ω := intg hΩ h1 h2 h3 ((hB.clm_apply hG).const_smul δ)
  have e : ∫ x in Ω, fderiv ℝ φ x ((A x + δ • B x) (G x)) =
      (∫ x in Ω, fderiv ℝ φ x (A x (G x))) + ∫ x in Ω, fderiv ℝ φ x (δ • B x (G x)) := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
  simp only [Pi.zero_apply, map_zero, integral_zero, sub_zero] at h4
  rw [e] at h4
  linarith

lemma sol_sub (hΩ : IsOpen Ω) {A : E → E →L[ℝ] E} {f : E → ℝ} {F : E → E} {v u : E → ℝ} {G H : E → E}
    (hA : ContinuousOn A Ω) (hG : ContinuousOn G Ω) (hH : ContinuousOn H Ω)
    (h : IsSol Ω A f F v G) (h' : IsSol Ω A f 0 u H) :
    IsSol Ω A 0 F (fun x => v x - u x) (fun x => G x - H x) := by
  refine ⟨fun x hx => by
    have := (h.grad x hx).hasFDerivAt.sub (h'.grad x hx).hasFDerivAt
    rw [← map_sub] at this
    exact this, h.cont.sub h'.cont, fun x hx => by
    rw [h.boundary x hx, h'.boundary x hx, sub_zero], fun φ h1 h2 h3 => ?_⟩
  have h4 := h.weak φ h1 h2 h3
  have h5 := h'.weak φ h1 h2 h3
  have i1 := intg hΩ h1 h2 h3 (hA.clm_apply hG)
  have i2 := intg hΩ h1 h2 h3 (hA.clm_apply hH)
  have e : ∫ x in Ω, fderiv ℝ φ x (A x (G x - H x)) =
      (∫ x in Ω, fderiv ℝ φ x (A x (G x))) - ∫ x in Ω, fderiv ℝ φ x (A x (H x)) := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
  simp only [Pi.zero_apply, map_zero, integral_zero, sub_zero, zero_mul] at h5 ⊢
  rw [e]
  linarith

lemma iter {W : Type} [NormedAddCommGroup W] {G : E → W} {q c : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hc : 0 ≤ c)
    (h : ∀ N, HolderBound Ω α N G → HolderBound Ω α (c + q * N) G) (h0 : ∃ M, HolderBound Ω α M G) :
    HolderBound Ω α (c / (1 - q)) G := by
  obtain ⟨M, hM⟩ := h0
  have hpos : 0 < 1 - q := by linarith
  have hk : ∀ k : ℕ, HolderBound Ω α (c / (1 - q) + q ^ k * (M - c / (1 - q))) G := by
    intro k
    induction k with
    | zero => simpa using hM
    | succ k ih =>
      have := h _ ih
      have e : c + q * (c / (1 - q) + q ^ k * (M - c / (1 - q))) =
          c / (1 - q) + q ^ (k + 1) * (M - c / (1 - q)) := by
        field_simp; ring
      rwa [e] at this
  have ht : Tendsto (fun k : ℕ => c / (1 - q) + q ^ k * (M - c / (1 - q))) atTop (𝓝 (c / (1 - q))) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (M - c / (1 - q))).const_add (c / (1 - q))
    simpa using this
  refine ⟨by positivity, fun x hx => ge_of_tendsto' ht fun k => (hk k).sup x hx, fun x hx y hy => ?_⟩
  exact ge_of_tendsto' (ht.mul_const _) fun k => (hk k).seminorm x hx y hy

lemma one_dim (l c β δ L : ℝ) (a b f v v' : ℝ → ℝ) (hl : 0 < l) (hδ : 0 ≤ δ) (hc : δ * β < c)
    (h : ∀ x ∈ Set.Ioo 0 l, c ≤ a x ∧ |b x| ≤ β ∧ |f x| ≤ L)
    (hv : ContinuousOn v (Set.Icc 0 l)) (h0 : v 0 = 0) (h1 : v l = 0)
    (hd : ∀ x ∈ Set.Ioo 0 l, HasDerivAt v (v' x) x)
    (hq : ∀ x ∈ Set.Ioo 0 l, HasDerivAt (fun y => (a y + δ * b y) * v' y) (-f x) x) :
    ∀ x ∈ Set.Ioo 0 l, |v' x| ≤ l * L / (c - δ * β) := by
  intro x hx
  obtain ⟨ξ, hξ, hz⟩ := exists_hasDerivAt_eq_zero hl hv (h0.trans h1.symm) hd
  have h2 := (convex_Ioo (0 : ℝ) l).norm_image_sub_le_of_norm_hasDerivWithin_le (C := L)
    (fun y hy => (hq y hy).hasDerivWithinAt) (fun y hy => by
      rw [norm_neg]; exact (h y hy).2.2) hξ hx
  simp only [hz, mul_zero, sub_zero, Real.norm_eq_abs, abs_mul] at h2
  have hL : 0 ≤ L := (abs_nonneg _).trans (h x hx).2.2
  have h3 : |x - ξ| ≤ l := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hξ.1, hξ.2]
  have h4 : c - δ * β ≤ |a x + δ * b x| := by
    refine le_trans ?_ (le_abs_self _)
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (h x hx).2.1) hδ
    linarith [(h x hx).1]
  rw [le_div_iff₀ (by linarith)]
  calc |v' x| * (c - δ * β) ≤ |v' x| * |a x + δ * b x| := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    _ = |a x + δ * b x| * |v' x| := mul_comm _ _
    _ ≤ L * |x - ξ| := h2
    _ ≤ L * l := mul_le_mul_of_nonneg_left h3 hL
    _ = l * L := mul_comm _ _

end P443253

theorem OMA.solution : type_of% @OMA.S_mo_443253_c2.main := by
  refine ⟨?_, P443253.one_dim⟩
  intro Ω α A B K β δ hΩ hα hA hK hest hB hδ hq f L v Gv hf hfL hL hM hv
  have hβ := hB.nonneg
  have hBc := P443253.HB_cont hα hB
  have hGc : ContinuousOn Gv Ω := by obtain ⟨M, hM⟩ := hM; exact P443253.HB_cont hα hM
  have hv' := P443253.sol_move hΩ hA hBc hGc hv
  have h1 : OMA.S_mo_443253_c2.HolderBound Ω α (K * L / (1 - 2 * K * β * δ)) Gv := by
    refine P443253.iter (by positivity) hq (by positivity) (fun N hN => ?_) hM
    have := hest f _ v Gv L _ hf hfL hL (P443253.HB_mul hδ hB hN) hM hv'
    have e : K * (L + 2 * δ * β * N) = K * L + 2 * K * β * δ * N := by ring
    rwa [e] at this
  refine ⟨h1, fun u Gu hMu hu => ?_⟩
  have hGu : ContinuousOn Gu Ω := by obtain ⟨M, hM⟩ := hMu; exact P443253.HB_cont hα hM
  have hw := P443253.sol_sub hΩ hA hGc hGu hv' hu
  have hex : ∃ M, OMA.S_mo_443253_c2.HolderBound Ω α M (fun x => Gv x - Gu x) := by
    obtain ⟨M1, m1⟩ := hM
    obtain ⟨M2, m2⟩ := hMu
    refine ⟨M1 + M2, add_nonneg m1.nonneg m2.nonneg, fun x hx =>
      (norm_sub_le _ _).trans (add_le_add (m1.sup x hx) (m2.sup x hx)), fun x hx y hy => ?_⟩
    have e : Gv x - Gu x - (Gv y - Gu y) = (Gv x - Gv y) - (Gu x - Gu y) := by abel
    rw [e, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (m1.seminorm x hx y hy) (m2.seminorm x hx y hy))
  have := hest 0 _ _ _ 0 _ measurable_zero (fun x _ => by simp) le_rfl (P443253.HB_mul hδ hB h1) hex hw
  have e : K * (0 + 2 * δ * β * (K * L / (1 - 2 * K * β * δ))) =
      2 * K * β * δ * (K * L / (1 - 2 * K * β * δ)) := by ring
  rwa [e] at this
