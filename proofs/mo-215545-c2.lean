import OMAStatements.S_mo_215545_c2
import Mathlib

namespace Y1_215545
open OMA.S_mo_215545_c2 MeasureTheory

variable {n : ℕ}

lemma ftc {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h : ContDiff ℝ 1 γ) (a b : ℝ) :
    ∫ s in a..b, deriv γ s = γ b - γ a :=
  intervalIntegral.integral_deriv_eq_sub (fun x _ => (h.differentiable one_ne_zero) x)
    ((h.continuous_deriv le_rfl).intervalIntegrable _ _)

lemma defect {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h : ContDiff ℝ 1 γ) (v : EuclideanSpace ℝ (Fin n))
    (hv : γ 1 = γ 0 + v) : ∫ s in (0 : ℝ)..1, ‖deriv γ s - v‖ ^ 2 = energy γ - ‖v‖ ^ 2 := by
  have hc := h.continuous_deriv le_rfl
  have h1 : ∫ s in (0 : ℝ)..1, inner ℝ v (deriv γ s) = ‖v‖ ^ 2 := by
    have := (innerSL ℝ v).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)
    simp only [innerSL_apply_apply] at this
    rw [this, ftc h, hv, add_sub_cancel_left, real_inner_self_eq_norm_sq]
  have h2 : ∀ s, ‖deriv γ s - v‖ ^ 2 = ‖deriv γ s‖ ^ 2 - 2 * inner ℝ v (deriv γ s) + ‖v‖ ^ 2 := by
    intro s; rw [norm_sub_sq_real, real_inner_comm]
  simp_rw [h2]
  have i1 : IntervalIntegrable (fun s => ‖deriv γ s‖ ^ 2) volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => 2 * inner ℝ v (deriv γ s)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i1.sub i2) (by simp), intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, h1]
  simp [energy]; ring

lemma straight {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h : ContDiff ℝ 1 γ) (v : EuclideanSpace ℝ (Fin n))
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, deriv γ s = v) : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s = γ 0 + s • v := by
  intro s hs
  have h1 := ftc h 0 s
  have h2 : ∫ x in (0 : ℝ)..s, deriv γ x = ∫ x in (0 : ℝ)..s, v := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hs.1] at hx
    exact hd x ⟨hx.1, hx.2.trans hs.2⟩
  rw [h2, intervalIntegral.integral_const, sub_zero] at h1
  rw [h1]; abel

lemma same {γ : ℝ → EuclideanSpace ℝ (Fin n)} (a v : EuclideanSpace ℝ (Fin n)) (h0 : proj (γ 0) = proj a)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s = γ 0 + s • v) : SameLoop γ (fun s => a + s • v) := by
  intro s hs
  rw [h s hs]
  funext i
  have := congrFun h0 i
  simp only [proj, PiLp.add_apply, AddCircle.coe_add] at this ⊢
  rw [this]

lemma eqcase {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h : ContDiff ℝ 1 γ) (v : EuclideanSpace ℝ (Fin n))
    (hv : γ 1 = γ 0 + v) (he : energy γ = ‖v‖ ^ 2) : ∀ s ∈ Set.Icc (0 : ℝ) 1, deriv γ s = v := by
  have hc := h.continuous_deriv le_rfl
  have h1 := defect h v hv
  rw [he, sub_self] at h1
  by_contra hne
  push Not at hne
  obtain ⟨s, hs, hs'⟩ := hne
  have : 0 < ∫ s in (0 : ℝ)..1, ‖deriv γ s - v‖ ^ 2 := by
    apply intervalIntegral.integral_pos one_pos (by fun_prop) (fun x _ => by positivity)
    exact ⟨s, hs, by have := norm_pos_iff.mpr (sub_ne_zero.mpr hs'); positivity⟩
  exact this.ne' h1

lemma geo {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h : ContDiff ℝ 1 γ) (v : EuclideanSpace ℝ (Fin n))
    (hv : γ 1 = γ 0 + v) (hg : IsGeodesic γ) : ∀ s ∈ Set.Icc (0 : ℝ) 1, deriv γ s = v := by
  have hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, deriv γ s = deriv γ 0 :=
    constant_of_has_deriv_right_zero (h.continuous_deriv le_rfl).continuousOn
      fun x hx => (hg x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt
  have h1 := straight h _ hc 1 (by simp)
  rw [hv, one_smul] at h1
  have := add_left_cancel h1
  rw [this]; exact hc

end Y1_215545

open OMA.S_mo_215545_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_215545_c2.main := by
  intro n P m
  have hP : ∀ i, ∃ x : ℝ, (x : AddCircle (1 : ℝ)) = P i := fun i => QuotientAddGroup.mk_surjective (P i)
  choose a ha using hP
  set A : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  have hA : proj A = P := funext ha
  have hd : deriv (fun s : ℝ => A + s • vec m) = fun _ => vec m := by
    funext s
    have : HasDerivAt (fun s : ℝ => A + s • vec m) ((1 : ℝ) • vec m) s :=
      ((hasDerivAt_id s).smul_const (vec m)).const_add A
    rw [this.deriv, one_smul]
  have hE : energy (fun s : ℝ => A + s • vec m) = ‖vec m‖ ^ 2 := by rw [energy, hd]; simp
  have hL : length (fun s : ℝ => A + s • vec m) = ‖vec m‖ := by rw [length, hd]; simp
  refine ⟨fun s => A + s • vec m, ⟨by fun_prop, by simp [hA], by simp⟩, ?_, hE, hL, ?_⟩
  · intro s _
    rw [hd]; exact hasDerivAt_const _ _
  · rintro γ ⟨h1, h2, h3⟩
    have h0 : proj (γ 0) = proj A := h2.trans hA.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hE]
      have := Y1_215545.defect h1 _ h3
      have h4 : 0 ≤ ∫ s in (0 : ℝ)..1, ‖deriv γ s - vec m‖ ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
      linarith
    · intro he
      exact Y1_215545.same _ _ h0 (Y1_215545.straight h1 _ (Y1_215545.eqcase h1 _ h3 (he.trans hE)))
    · rw [hL]
      have := Y1_215545.ftc h1 0 1
      rw [h3, add_sub_cancel_left] at this
      rw [← this]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    · intro hg
      exact Y1_215545.same _ _ h0 (Y1_215545.straight h1 _ (Y1_215545.geo h1 _ h3 hg))
