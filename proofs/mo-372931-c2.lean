import OMAStatements.S_mo_372931_c2
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_372931_c2 Filter
open scoped Topology

private lemma sqPos (a x : Space) (h : x ≠ a) : 0 < distSq a x := by
  unfold distSq
  by_contra! hn
  apply h
  funext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0 - a 0),sq_nonneg (x 1 - a 1),
    sq_nonneg (x 2 - a 2)]

private lemma second (s : ℝ → ℝ) (d : ℝ) (hp : 0 < s 0)
    (e : ∀ t, s t = (d+t)^2 + (s 0 - d^2)) :
    deriv (deriv fun t => (Real.sqrt (s t))⁻¹) 0 =
      (3 * d^2 - Real.sqrt (s 0)^2) / Real.sqrt (s 0)^5 := by
  have hd (t : ℝ) : HasDerivAt (fun y => d+y) 1 t := (hasDerivAt_id' t).const_add d
  have hs (t : ℝ) : HasDerivAt s (2 * (d+t)) t := by
    have hh : HasDerivAt (fun y => (d+y)^2 + (s 0 - d^2)) (2 * (d+t)) t := by
      simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using
        ((hd t).fun_pow 2).add_const (s 0 - d^2)
    exact (show (fun y => (d+y)^2 + (s 0-d^2)) = s from (funext e).symm) ▸ hh
  have ev : deriv (fun t => (Real.sqrt (s t))⁻¹) =ᶠ[𝓝 0]
      (fun t => -(d+t) / Real.sqrt (s t)^3) := by
    filter_upwards [(hs 0).continuousAt.eventually (lt_mem_nhds hp)] with t ht
    have r := (Real.sqrt_pos.mpr ht).ne'
    have h := ((hs t).sqrt (show 0 < s t from ht).ne').inv r
    change deriv ((fun t => Real.sqrt (s t))⁻¹) t = _
    rw [h.deriv]
    field_simp
    <;> ring
  have r := (Real.sqrt_pos.mpr hp).ne'
  have nd : HasDerivAt (fun t => -(d+t)) (-1) 0 := HasDerivAt.neg (hd 0)
  have h := nd.fun_div (((hs 0).sqrt hp.ne').fun_pow 3) (pow_ne_zero 3 r)
  rw [ev.deriv_eq, h.deriv]
  norm_num
  field_simp
  <;> ring

private lemma squareAnalytic (a x : Space) : AnalyticAt ℝ (distSq a) x := by
  have h (i : Fin 3) : AnalyticAt ℝ (fun y : Space => (y i - a i)^2) x := by
    have hi : AnalyticAt ℝ (fun y : Space => y i) x :=
      (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).analyticAt x
    exact (hi.sub analyticAt_const).pow _
  exact ((h 0).add (h 1)).add (h 2)

theorem OMA.solution : type_of% @OMA.S_mo_372931_c2.main := by
  intro K V a sub conn ext ha hk
  constructor
  · intro x hx
    have hp := sqPos a x hx
    constructor
    · have hs : ContDiffAt ℝ 2 (distSq a) x := (squareAnalytic _ _).contDiffAt
      exact (hs.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
    · let u := fun t => distSq a ![x 0 + t, x 1, x 2]
      let v := fun t => distSq a ![x 0, x 1 + t, x 2]
      let w := fun t => distSq a ![x 0, x 1, x 2 + t]
      have hu : u 0 = distSq a x := by simp [u,distSq]
      have hv : v 0 = distSq a x := by simp [v,distSq]
      have hw : w 0 = distSq a x := by simp [w,distSq]
      have h0 := second u (x 0-a 0) (hu.symm ▸ hp) (by intro t; simp [u,distSq]; ring)
      have h1 := second v (x 1-a 1) (hv.symm ▸ hp) (by intro t; simp [v,distSq]; ring)
      have h2 := second w (x 2-a 2) (hw.symm ▸ hp) (by intro t; simp [w,distSq]; ring)
      unfold lap newton
      rw [h0,h1,h2,hu,hv,hw,Real.sq_sqrt hp.le,← add_div,← add_div]
      have z : 3 * (x 0 - a 0)^2 - distSq a x +
          (3 * (x 1 - a 1)^2 - distSq a x) + (3 * (x 2 - a 2)^2 - distSq a x) = 0 := by
        unfold distSq
        ring
      rw [z, zero_div]
  · rintro ⟨f,an,eq⟩
    obtain ⟨b,hb⟩ := ext
    have hb' : b ∈ Kᶜ := fun h => interior_subset hb (sub h)
    have g : AnalyticOnNhd ℝ (fun x => distSq a x * f x ^ 2) Kᶜ :=
      fun x hx => (squareAnalytic _ _).mul ((an x hx).pow _)
    have ev : (fun x => distSq a x * f x ^ 2) =ᶠ[𝓝 b] (fun _ => 1) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hb] with x hx
      have hp := sqPos a x (fun h => hx (h.symm ▸ ha))
      rw [eq hx,newton,inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel₀ hp.ne']
    have u := g.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) conn hb' ev
    have z := u (show a ∈ Kᶜ from hk)
    simp [distSq] at z
