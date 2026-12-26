import OMAStatements.S_mo_236518
import Mathlib

namespace OMA_H_S
open OMA.S_mo_236518 Real Set Filter Topology
open scoped ContDiff

lemma Bs : ContDiff ℝ ∞ B := expNegInvGlue.contDiff.comp contDiff_sin

lemma dB (x : ℝ) : HasDerivAt B (G x * B x) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (sin x)
  simp at h
  have := h.comp x (hasDerivAt_sin x)
  refine HasDerivAt.congr_deriv (f := B) this ?_
  show _ = (sin x)⁻¹ ^ 2 * cos x * expNegInvGlue (sin x)
  ring

lemma ds : ContDiff ℝ ∞ (deriv B) := (contDiff_infty_iff_deriv.mp Bs).2
lemma dds : ContDiff ℝ ∞ (deriv (deriv B)) := (contDiff_infty_iff_deriv.mp ds).2

lemma cs : ContDiff ℝ ∞ coeff := by
  have h : ContDiff ℝ ∞ (fun x => (G x)^2 * B x) := by
    have h0 : ContDiff ℝ ∞ (fun y : ℝ => (Polynomial.X^4 : Polynomial ℝ).eval y⁻¹ * expNegInvGlue y) :=
      expNegInvGlue.contDiff_polynomial_eval_inv_mul _
    have h1 := (contDiff_cos.pow 2).mul (h0.comp contDiff_sin)
    have e2 : (fun x => (G x)^2 * B x) = fun x => cos x ^ 2 * ((fun y : ℝ => (Polynomial.X^4 : Polynomial ℝ).eval y⁻¹ * expNegInvGlue y) ∘ sin) x := by
      funext x
      simp only [G, B, Function.comp_apply, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [e2]
    exact h1
  have e : coeff = fun x => B x - 2 * deriv (deriv B) x - 2 * ((G x)^2 * B x) := by
    funext x; unfold coeff; ring
  rw [e]
  exact (Bs.sub (contDiff_const.mul dds)).sub (contDiff_const.mul h)

lemma second (f : ℝ → ℝ) (hf : Continuous f) (x0 : ℝ) (hm : IsLocalMax f x0) :
    deriv (deriv f) x0 ≤ 0 := by
  by_contra h
  push Not at h
  have h1 := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hf.continuousAt
  have h2 : f =ᶠ[𝓝 x0] fun _ => f x0 := by
    filter_upwards [h1, hm] with y a b
    exact le_antisymm b a
  have h3 := h2.deriv.deriv_eq
  simp at h3
  linarith

lemma le0 (e : Bool) (u : ℝ × ℝ → ℝ) (hc : Continuous u)
    (px : ∀ t, Function.Periodic (fun x => u (x,t)) (2*π))
    (pt : ∀ x, Function.Periodic (fun t => u (x,t)) (2*π))
    (h : ∀ x t, op e u x t = 0) : ∀ p, u p ≤ 0 := by
  have hK : IsCompact (Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)).Nonempty :=
    ⟨(0,0), ⟨le_rfl, two_pi_pos.le⟩, ⟨le_rfl, two_pi_pos.le⟩⟩
  obtain ⟨⟨x0, t0⟩, _, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  have glob : ∀ x t, u (x,t) ≤ u (x0,t0) := by
    intro x t
    obtain ⟨y, hy, e1⟩ := (px t).exists_mem_Ico₀ two_pi_pos x
    obtain ⟨s, hs, e2⟩ := (pt y).exists_mem_Ico₀ two_pi_pos t
    have e1' : u (x,t) = u (y,t) := e1
    have e2' : u (y,t) = u (y,s) := e2
    rw [e1', e2']
    exact hmax (show (y,s) ∈ _ from ⟨Ico_subset_Icc_self hy, Ico_subset_Icc_self hs⟩)
  have cx : Continuous (fun z => u (z,t0)) := hc.comp (by fun_prop)
  have ct : Continuous (fun z => u (x0,z)) := hc.comp (by fun_prop)
  have mx : IsLocalMax (fun z => u (z,t0)) x0 := Eventually.of_forall (fun z => glob z t0)
  have mt : IsLocalMax (fun z => u (x0,z)) t0 := Eventually.of_forall (fun z => glob x0 z)
  have h1 := second _ cx _ mx
  have h2 := second _ ct _ mt
  have h3 := mt.deriv_eq_zero
  have h4 := h x0 t0
  unfold op at h4
  have : u (x0,t0) ≤ 0 := by
    cases e
    · simp only [Bool.false_eq_true, if_false] at h4
      linarith
    · simp only [if_true] at h4
      linarith
  intro p
  exact (glob p.1 p.2).trans this

lemma zero (e : Bool) (u : ℝ × ℝ → ℝ) (hu : solves e 0 u) : u = 0 := by
  obtain ⟨hs, px, pt, h⟩ := hu
  have h0 : ∀ x t, op e u x t = 0 := fun x t => by rw [h]; ring
  have a := le0 e u hs.continuous px pt h0
  have b := le0 e (fun p => -u p) hs.continuous.neg
    (fun t x => congrArg Neg.neg (px t x)) (fun x t => congrArg Neg.neg (pt x t)) (fun x t => by
      have := h0 x t
      unfold op at this ⊢
      simp only [deriv.fun_neg', deriv.fun_neg]
      cases e
      · simp only [Bool.false_eq_true, if_false] at this ⊢
        linarith
      · simp only [if_true] at this ⊢
        linarith)
  funext p
  have := b p
  have := a p
  simp only [Pi.zero_apply]
  linarith

lemma ucpiff (e strong : Bool) (a : ℝ) (ha : 0 ≤ a) : ucp e strong a ↔ a = 0 := by
  constructor
  · intro h
    by_contra hne
    have apos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
    set u : ℝ × ℝ → ℝ := fun p => a^2 * (B p.1)^2 with hu
    have su : solves e a u := by
      refine ⟨contDiff_const.mul ((Bs.comp contDiff_fst).pow 2), ?_, ?_, ?_⟩
      · intro t x
        simp [hu, B, sin_add_two_pi]
      · intro x t
        rfl
      · intro x t
        have d1 : deriv (fun z => u (z,t)) = fun z => a^2 * (2 * B z * (G z * B z)) := by
          funext z
          have h5 : HasDerivAt (fun y => a^2 * (B y)^2) (a^2 * (2 * B z * (G z * B z))) z :=
            (((dB z).pow 2).const_mul (a^2)).congr_deriv (by norm_num)
          exact h5.deriv
        have d1' : (fun z => a^2 * (2 * B z * (G z * B z))) = fun z => a^2 * (2 * B z * deriv B z) := by
          funext z; rw [(dB z).deriv]
        have d2 : deriv (fun z => a^2 * (2 * B z * deriv B z)) x
            = a^2 * (2 * (G x * B x) * deriv B x + 2 * B x * deriv (deriv B) x) := by
          have h2 : HasDerivAt (deriv B) (deriv (deriv B) x) x :=
            ((ds.differentiable (by simp)) x).hasDerivAt
          exact ((((dB x).const_mul 2).mul h2).const_mul (a^2)).deriv
        have dt : (fun z => u (x,z)) = fun _ => a^2 * (B x)^2 := rfl
        have sq : √|u (x,t)| = a * B x := by
          have : u (x,t) = (a * B x)^2 := by simp only [hu]; ring
          rw [this, abs_of_nonneg (sq_nonneg _), sqrt_sq]
          exact mul_nonneg ha (expNegInvGlue.nonneg _)
        unfold op
        rw [d1, d1', d2, sq, dt, (dB x).deriv]
        simp only [deriv_const', deriv_const, neg_zero, ite_self, add_zero, hu, coeff]
        ring
    have s0 : solves e a 0 := by
      refine ⟨contDiff_const, fun t x => rfl, fun x t => rfl, fun x t => ?_⟩
      unfold op
      simp [Pi.zero_def]
    have ev : u =ᶠ[𝓝 (-(π/2), 0)] 0 := by
      have : ∀ᶠ p : ℝ × ℝ in 𝓝 (-(π/2), 0), sin p.1 < 0 := by
        have hc : Continuous (fun p : ℝ × ℝ => sin p.1) := by fun_prop
        exact hc.continuousAt.eventually_lt_const (by simp)
      filter_upwards [this] with p hp
      simp [hu, B, expNegInvGlue.zero_of_nonpos hp.le]
    have sm : same strong u 0 := by
      refine ⟨(-(π/2), 0), ?_⟩
      split_ifs
      · intro n
        exact (ev.iteratedFDeriv ℝ n).self_of_nhds
      · exact ev
    have := congrFun (h u 0 su s0 sm) (π/2, 0)
    have hp : 0 < B (π/2) := by
      unfold B
      rw [sin_pi_div_two]
      exact expNegInvGlue.pos_of_pos one_pos
    have : 0 < u (π/2, 0) := by
      simp only [hu]
      positivity
    simp_all
  · rintro rfl u v hu hv _
    rw [zero e u hu, zero e v hv]

end OMA_H_S

open OMA.S_mo_236518 in
theorem OMA.solution : type_of% @OMA.S_mo_236518.main := by
  refine ⟨OMA_H_S.cs, fun e strong => ⟨OMA_H_S.ucpiff e strong, ?_⟩⟩
  rintro ⟨d, h1, h2⟩
  have n0 : name (fun _ => 0) 0 := fun n => by
    simp only [Rat.cast_zero, sub_zero, abs_zero]; positivity
  obtain ⟨N, hN⟩ := h2 0 le_rfl _ n0
  set b : ℚ := 1/((N:ℚ)+1) with hb
  have bpos : (0:ℝ) < b := by rw [hb]; push_cast; positivity
  have nr : name (fun k => if k ≤ N then 0 else b) (b:ℝ) := by
    intro k
    dsimp only
    split_ifs with hk
    · rw [Rat.cast_zero, zero_sub, abs_neg, abs_of_pos bpos, hb]
      push_cast
      apply one_div_le_one_div_of_le (by positivity)
      have : (k:ℝ) ≤ N := by exact_mod_cast hk
      linarith
    · rw [sub_self, abs_zero]; positivity
  have h3 := hN _ bpos.le _ nr (fun k hk => if_pos hk)
  have h4 := (h1 0 le_rfl _ n0).mpr ((OMA_H_S.ucpiff e strong 0 le_rfl).mpr rfl)
  have h5 := (h1 _ bpos.le _ nr).mp (h3.mpr h4)
  exact absurd ((OMA_H_S.ucpiff e strong _ bpos.le).mp h5) bpos.ne'
