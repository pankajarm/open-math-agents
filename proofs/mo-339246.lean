import OMAStatements.S_mo_339246
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212H
open MeasureTheory Set

section
variable {T L : ℝ} {g : ℝ → ℝ → ℝ}

lemma sliceX (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc 0 L)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ContinuousOn (fun x => g t x) (Icc 0 L) :=
  hg.comp (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ => (t, x)))
    (fun x hx => ⟨ht, hx⟩)

lemma sliceT (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc 0 L)) {x : ℝ}
    (hx : x ∈ Icc 0 L) : ContinuousOn (fun t => g t x) (Icc 0 T) :=
  hg.comp (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ => (t, x)))
    (fun t ht => ⟨ht, hx⟩)

lemma iiX (hL : 0 < L) (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc 0 L)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : IntervalIntegrable (fun x => g t x) volume 0 L := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hL.le]; exact sliceX hg ht

lemma iiT (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc 0 L)) {x t : ℝ}
    (hx : x ∈ Icc 0 L) (ht : t ∈ Icc 0 T) : IntervalIntegrable (fun s => g s x) volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht.1]
  exact (sliceT hg hx).mono (Icc_subset_Icc le_rfl ht.2)

lemma pcont (hT : 0 < T) (hL : 0 < L) (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc 0 L)) :
    ContinuousOn (fun t => ∫ x in (0 : ℝ)..L, g t x) (Icc 0 T) := by
  let G : ℝ → ℝ → ℝ := fun t x =>
    g (projIcc 0 T hT.le t : ℝ) (projIcc 0 L hL.le x : ℝ)
  have hG : Continuous (Function.uncurry G) := by
    have hm : Continuous fun z : ℝ × ℝ =>
        (((projIcc 0 T hT.le z.1 : Icc 0 T) : ℝ), ((projIcc 0 L hL.le z.2 : Icc 0 L) : ℝ)) := by
      fun_prop
    exact hg.comp_continuous hm (fun z => ⟨(projIcc 0 T hT.le z.1).2, (projIcc 0 L hL.le z.2).2⟩)
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hG 0 L
  refine hc.continuousOn.congr (fun t ht => ?_)
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le hL.le] at hx
  simp only [G, projIcc_of_mem _ ht, projIcc_of_mem _ hx]

end

theorem sol : type_of% @OMA.S_mo_339246.main := by
  intro T L p u u_t u_x u_xx u_tx hT hL hp cu cut cux cuxx cutx hut hux huxx hutx hutx' hbc hpde
  intro J I
  have hp1 : (0 : ℝ) < p + 1 := by linarith
  have hp1' : p + 1 ≠ 0 := hp1.ne'
  -- continuity of the auxiliary functions on the rectangle
  have cA : ContinuousOn (Function.uncurry fun t x => u_x t x ^ 2) (Icc 0 T ×ˢ Icc 0 L) :=
    cux.pow 2
  have cB : ContinuousOn (Function.uncurry fun t x => |u t x| ^ (p + 1)) (Icc 0 T ×ˢ Icc 0 L) :=
    cu.abs.rpow_const (fun _ _ => Or.inr hp1.le)
  have cK : ContinuousOn (Function.uncurry fun t x => u_t t x ^ 2) (Icc 0 T ×ˢ Icc 0 L) :=
    cut.pow 2
  have cP : ContinuousOn (Function.uncurry fun t x => |u t x| ^ (p - 1) * u t x * u_t t x)
      (Icc 0 T ×ˢ Icc 0 L) :=
    ((cu.abs.rpow_const (fun _ _ => Or.inr (by linarith))).mul cu).mul cut
  have cQ : ContinuousOn (Function.uncurry fun t x => u_x t x * u_tx t x) (Icc 0 T ×ˢ Icc 0 L) :=
    cux.mul cutx
  have cX : ContinuousOn (Function.uncurry fun t x => u_xx t x * u_t t x) (Icc 0 T ×ˢ Icc 0 L) :=
    cuxx.mul cut
  have cφ : ContinuousOn (Function.uncurry fun t x =>
      u_x t x * u_tx t x - |u t x| ^ (p - 1) * u t x * u_t t x) (Icc 0 T ×ˢ Icc 0 L) :=
    cQ.sub cP
  have cΦ : ContinuousOn (Function.uncurry fun t x =>
      1 / 2 * u_x t x ^ 2 - 1 / (p + 1) * |u t x| ^ (p + 1)) (Icc 0 T ×ˢ Icc 0 L) :=
    (cA.const_smul (1 / 2 : ℝ)).sub (cB.const_smul (1 / (p + 1)))
  -- J as a single integral
  have hJ : ∀ t ∈ Icc 0 T, J t = ∫ x in (0 : ℝ)..L,
      (1 / 2 * u_x t x ^ 2 - 1 / (p + 1) * |u t x| ^ (p + 1)) := by
    intro t ht
    show (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, u_x t x ^ 2) -
        (1 / (p + 1)) * (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1)) = _
    rw [intervalIntegral.integral_sub ((iiX hL cA ht).const_mul _) ((iiX hL cB ht).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  -- Step A: FTC in time for each x
  have stepA : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      (1 / 2 * u_x t x ^ 2 - 1 / (p + 1) * |u t x| ^ (p + 1)) -
        (1 / 2 * u_x 0 x ^ 2 - 1 / (p + 1) * |u 0 x| ^ (p + 1)) =
      ∫ s in (0 : ℝ)..t, (u_x s x * u_tx s x - |u s x| ^ (p - 1) * u s x * u_t s x) := by
    intro t ht x hx
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have h1 := (hutx s hs' x hx).pow 2
      have h2 := (hasDerivAt_abs_rpow (u s x) (by linarith : (1 : ℝ) < p + 1)).comp s
        (hut s hs' x hx)
      have h3 := (h1.const_mul (1 / 2 : ℝ)).sub (h2.const_mul (1 / (p + 1)))
      refine h3.congr_deriv ?_
      have e : p + 1 - 2 = p - 1 := by ring
      rw [e]
      field_simp
      ring
    · exact iiT cφ hx ht
  -- Step C: integration by parts in space
  have stepC : ∀ s ∈ Icc 0 T,
      (∫ x in (0 : ℝ)..L, (u_x s x * u_tx s x - |u s x| ^ (p - 1) * u s x * u_t s x)) =
        -∫ x in (0 : ℝ)..L, u_t s x ^ 2 := by
    intro s hs
    have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun x => u_x s x) (v := fun x => u_t s x) (u' := fun x => u_xx s x)
      (v' := fun x => u_tx s x) (a := 0) (b := L)
      (by rw [uIcc_of_le hL.le]; exact sliceX cux hs)
      (by rw [uIcc_of_le hL.le]; exact sliceX cut hs)
      (fun x hx => huxx s hs x (by
        rw [min_eq_left hL.le, max_eq_right hL.le] at hx; exact Ioo_subset_Icc_self hx))
      (fun x hx => hutx' s hs x (by
        rw [min_eq_left hL.le, max_eq_right hL.le] at hx; exact Ioo_subset_Icc_self hx))
      (iiX hL cuxx hs) (iiX hL cutx hs)
    simp only [(hbc s hs).1, (hbc s hs).2, mul_zero, sub_zero, zero_sub] at ibp
    have e2 : (∫ x in (0 : ℝ)..L, u_t s x ^ 2) =
        ∫ x in (0 : ℝ)..L, (u_xx s x * u_t s x + |u s x| ^ (p - 1) * u s x * u_t s x) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [uIcc_of_le hL.le] at hx
      have := hpde s hs x hx
      have e3 : u_t s x = u_xx s x + u s x * |u s x| ^ (p - 1) := by linarith
      rw [sq]; nth_rewrite 1 [e3]; ring
    rw [e2, intervalIntegral.integral_sub (iiX hL cQ hs) (iiX hL cP hs),
      intervalIntegral.integral_add (iiX hL cX hs) (iiX hL cP hs), ibp]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    show (∫ x in (0 : ℝ)..L, u_x t x ^ 2) - (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1)) =
      2 * ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, u_x t x ^ 2) -
        (1 / (p + 1)) * (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1))) -
        ((p - 1) / (p + 1)) * (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1))
    field_simp
    ring
  · intro t ht
    have hsub : J t - J 0 = ∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t,
        (u_x s x * u_tx s x - |u s x| ^ (p - 1) * u s x * u_t s x) := by
      rw [hJ t ht, hJ 0 hT0, ← intervalIntegral.integral_sub (iiX hL cΦ ht) (iiX hL cΦ hT0)]
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [uIcc_of_le hL.le] at hx
      exact stepA t ht x hx
    have hswap : (∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t,
        (u_x s x * u_tx s x - |u s x| ^ (p - 1) * u s x * u_t s x)) =
        ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L,
        (u_x s x * u_tx s x - |u s x| ^ (p - 1) * u s x * u_t s x) := by
      apply intervalIntegral_intervalIntegral_swap
      have hc : ContinuousOn (Function.uncurry fun x s =>
          u_x s x * u_tx s x - |u s x| ^ (p - 1) * u s x * u_t s x) (Icc 0 L ×ˢ Icc 0 T) :=
        cφ.comp continuous_swap.continuousOn (fun z (hz : z ∈ Icc 0 L ×ˢ Icc 0 T) => ⟨hz.2, hz.1⟩)
      refine (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
      rw [uIoc_of_le hL.le, uIoc_of_le ht.1]
      exact prod_mono Ioc_subset_Icc_self (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
    have hD : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L,
        (u_x s x * u_tx s x - |u s x| ^ (p - 1) * u s x * u_t s x)) =
        -∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, u_t s x ^ 2 := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [uIcc_of_le ht.1] at hs
      exact stepC s ⟨hs.1, hs.2.trans ht.2⟩
    linarith
  · exact ((pcont hT hL cA).const_smul (1 / 2 : ℝ)).sub ((pcont hT hL cB).const_smul (1 / (p + 1)))
  · exact (pcont hT hL cA).sub (pcont hT hL cB)

end OMA.X212H

theorem OMA.solution : type_of% @OMA.S_mo_339246.main := OMA.X212H.sol
