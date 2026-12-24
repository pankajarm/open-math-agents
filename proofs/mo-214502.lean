import OMAStatements.S_mo_214502
import Mathlib
namespace OMA_H_S
open OMA.S_mo_214502 MeasureTheory

lemma prim (f : ℝ → ℝ) (hf : Continuous f) (z : ℝ) : HasDerivAt (fun z => ∫ y in (0:ℝ)..z, f y) (f z) z :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

lemma split (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    ∫ y in a..b, f y = (∫ y in (0:ℝ)..b, f y) - ∫ y in (0:ℝ)..a, f y :=
  (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

lemma dt (f : ℝ → ℝ) (hf : Continuous f) (x t : ℝ) :
    HasDerivAt (fun s => dalembert f s x) ((1/2) * (f (x+t) + f (x-t))) t := by
  have e : (fun s => dalembert f s x) = fun s => (1/2) * ((∫ y in (0:ℝ)..(x+s), f y) - ∫ y in (0:ℝ)..(x-s), f y) := by
    funext s; unfold dalembert; rw [split f hf]
  rw [e]
  have h1 := (prim f hf (x+t)).comp t ((hasDerivAt_id t).const_add x)
  have h2 := (prim f hf (x-t)).comp t ((hasDerivAt_id t).const_sub x)
  refine ((h1.sub h2).const_mul (1/2)).congr_deriv ?_
  ring

lemma dx (f : ℝ → ℝ) (hf : Continuous f) (x t : ℝ) :
    HasDerivAt (fun s => dalembert f t s) ((1/2) * (f (x+t) - f (x-t))) x := by
  have e : (fun s => dalembert f t s) = fun s => (1/2) * ((∫ y in (0:ℝ)..(s+t), f y) - ∫ y in (0:ℝ)..(s-t), f y) := by
    funext s; unfold dalembert; rw [split f hf]
  rw [e]
  have h1 := (prim f hf (x+t)).comp x ((hasDerivAt_id x).add_const t)
  have h2 := (prim f hf (x-t)).comp x ((hasDerivAt_id x).sub_const t)
  refine ((h1.sub h2).const_mul (1/2)).congr_deriv ?_
  ring

lemma wave (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (t x : ℝ) :
    deriv (fun s => deriv (fun r => dalembert f r x) s) t =
    deriv (fun z => deriv (fun w => dalembert f t w) z) x := by
  have hc := hf.continuous
  have hd : ∀ z, HasDerivAt f (deriv f z) z := fun z => (hf.differentiable (by norm_num) z).hasDerivAt
  have e1 : (fun s => deriv (fun r => dalembert f r x) s) = fun s => (1/2) * (f (x+s) + f (x-s)) := by
    funext s; exact (dt f hc x s).deriv
  have e2 : (fun z => deriv (fun w => dalembert f t w) z) = fun z => (1/2) * (f (z+t) - f (z-t)) := by
    funext z; exact (dx f hc z t).deriv
  rw [e1, e2]
  have a := (hd (x+t)).comp t ((hasDerivAt_id t).const_add x)
  have b := (hd (x-t)).comp t ((hasDerivAt_id t).const_sub x)
  have c := (hd (x+t)).comp x ((hasDerivAt_id x).add_const t)
  have d := (hd (x-t)).comp x ((hasDerivAt_id x).sub_const t)
  have A : HasDerivAt (fun s => (1/2) * (f (x+s) + f (x-s))) ((1/2) * (deriv f (x+t) - deriv f (x-t))) t :=
    ((a.add b).const_mul (1/2)).congr_deriv (by ring)
  have B : HasDerivAt (fun z => (1/2) * (f (z+t) - f (z-t))) ((1/2) * (deriv f (x+t) - deriv f (x-t))) x :=
    ((c.sub d).const_mul (1/2)).congr_deriv (by ring)
  rw [A.deriv, B.deriv]

lemma mode (lam : ℝ) (h : 0 ≤ lam) :
      waveMode lam 0 = 0 ∧
      deriv (waveMode lam) 0 = 1 ∧
      (∀ t : ℝ, deriv (deriv (waveMode lam)) t + lam * waveMode lam t = 0) ∧
      (∀ t : ℝ, |waveMode lam t| ≤ |t|) := by
  by_cases h0 : lam = 0
  · have e : waveMode lam = fun t => t := by funext t; simp [waveMode, h0]
    rw [e]; simp [h0]
  · have hl : 0 < lam := lt_of_le_of_ne h (Ne.symm h0)
    set r := Real.sqrt lam with hr
    have r0 : 0 < r := Real.sqrt_pos.2 hl
    have r2 : r^2 = lam := Real.sq_sqrt h
    have e : waveMode lam = fun t => Real.sin (t * r) / r := by funext t; simp [waveMode, h0, hr]
    have d1 : deriv (waveMode lam) = fun t => Real.cos (t*r) := by
      funext t; rw [e]
      have := (((hasDerivAt_id t).mul_const r).sin.div_const r)
      simp only [id_eq] at this
      rw [this.deriv]; field_simp
    refine ⟨by simp [e], by simp [d1], fun t => ?_, fun t => ?_⟩
    · have := ((hasDerivAt_id t).mul_const r).cos
      simp only [id_eq] at this
      rw [d1, this.deriv, e, ← r2]; field_simp; ring
    · rw [e]; simp only [abs_div, abs_of_pos r0]
      rw [div_le_iff₀ r0]
      have := Real.abs_sin_le_abs (x := t*r)
      rwa [abs_mul, abs_of_pos r0] at this

lemma energy (u : ℝ → ℝ → ℝ) (x0 T : ℝ) (hT : 0 < T)
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hw : ∀ t x : ℝ, deriv (fun s => deriv (fun r => u r x) s) t =
        deriv (fun z => deriv (fun w => u t w) z) x) :
    (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (coneEnergy u x0 T)
        (-(1 / 2 : ℝ) *
          ((deriv (fun s => u s (x0 + (T - t))) t -
              deriv (fun z => u t z) (x0 + (T - t))) ^ 2 +
           (deriv (fun s => u s (x0 - (T - t))) t +
              deriv (fun z => u t z) (x0 - (T - t))) ^ 2)) t) ∧
      ((∀ y ∈ Set.Icc (x0 - T) (x0 + T), u 0 y = 0 ∧ deriv (fun s => u s y) 0 = 0) →
        u T x0 = 0) := by
  set U := Function.uncurry u with hU
  have hd : Differentiable ℝ U := hu.differentiable (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ U) := hu.fderiv_right (m := 1) (by norm_num)
  have hDd : Differentiable ℝ (fderiv ℝ U) := hD.differentiable (by norm_num)
  let ut : ℝ × ℝ → ℝ := fun p => fderiv ℝ U p (1,0)
  let ux : ℝ × ℝ → ℝ := fun p => fderiv ℝ U p (0,1)
  have l1 : ∀ x s : ℝ, HasDerivAt (fun s : ℝ => (s, x)) ((1:ℝ),(0:ℝ)) s := fun x s =>
    (hasDerivAt_id s).prodMk (hasDerivAt_const _ _)
  have l2 : ∀ t y : ℝ, HasDerivAt (fun y : ℝ => (t, y)) ((0:ℝ),(1:ℝ)) y := fun t y =>
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id y)
  have du1 : ∀ s x : ℝ, HasDerivAt (fun s => u s x) (ut (s,x)) s := fun s x => by
    have h := (hd (s,x)).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s,x)) s (l1 x s)
    exact h
  have du2 : ∀ s x : ℝ, HasDerivAt (fun y => u s y) (ux (s,x)) x := fun s x =>
    (hd (s,x)).hasFDerivAt.comp_hasDerivAt x (l2 s x)
  have e1 : ∀ s x : ℝ, deriv (fun s => u s x) s = ut (s,x) := fun s x => (du1 s x).deriv
  have e2 : ∀ s x : ℝ, deriv (fun y => u s y) x = ux (s,x) := fun s x => (du2 s x).deriv
  have dD : ∀ (p v : ℝ × ℝ), HasFDerivAt (fun q => fderiv ℝ U q v)
      ((fderiv ℝ (fderiv ℝ U) p).flip v) p := fun p v => by
    have := (hDd p).hasFDerivAt.clm_apply (hasFDerivAt_const v p)
    simpa using this
  have key : ∀ t x : ℝ, fderiv ℝ (fderiv ℝ U) (t,x) (1,0) (1,0)
      = fderiv ℝ (fderiv ℝ U) (t,x) (0,1) (0,1) := fun t x => by
    have h := hw t x
    have a : (fun s => deriv (fun r => u r x) s) = fun s => ut (s,x) := funext fun s => e1 s x
    have b : (fun z => deriv (fun w => u t w) z) = fun z => ux (t,z) := funext fun s => e2 t s
    rw [a, b] at h
    have c : HasDerivAt (fun s => ut (s,x)) (fderiv ℝ (fderiv ℝ U) (t,x) (1,0) (1,0)) t := by
      have h := (dD (t,x) (1,0)).comp_hasDerivAt (f := fun s : ℝ => (s,x)) t (l1 x t)
      exact h
    have d : HasDerivAt (fun z => ux (t,z)) (fderiv ℝ (fderiv ℝ U) (t,x) (0,1) (0,1)) x :=
      (dD (t,x) (0,1)).comp_hasDerivAt x (l2 t x)
    rwa [c.deriv, d.deriv] at h
  have sym : ∀ p : ℝ × ℝ, fderiv ℝ (fderiv ℝ U) p (1,0) (0,1) = fderiv ℝ (fderiv ℝ U) p (0,1) (1,0) :=
    fun p => ((hu.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)).eq _ _
  have trans : ∀ (σ : ℝ), σ^2 = 1 → ∀ c s : ℝ,
      ut (s, c - σ*s) + σ * ux (s, c - σ*s) = ut (0, c) + σ * ux (0, c) := by
    intro σ hσ c s
    have H : ∀ s, HasDerivAt (fun s => ut (s, c - σ*s) + σ * ux (s, c - σ*s)) 0 s := by
      intro s
      have l : HasDerivAt (fun s : ℝ => (s, c - σ*s)) ((1:ℝ), -σ) s := by
        have := (hasDerivAt_id s).prodMk (((hasDerivAt_id s).const_mul σ).const_sub c)
        simpa using this
      have A := (dD (s, c-σ*s) (1,0)).comp_hasDerivAt s l
      have B := (dD (s, c-σ*s) (0,1)).comp_hasDerivAt s l
      refine (A.add (B.const_mul σ)).congr_deriv ?_
      have ev : ((1:ℝ), -σ) = ((1:ℝ),(0:ℝ)) + (-σ) • ((0:ℝ),(1:ℝ)) := by simp
      rw [ev]
      simp only [ContinuousLinearMap.flip_apply, map_add, map_smul, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [key, sym]
      linear_combination (-(fderiv ℝ (fderiv ℝ U) (s, c-σ*s) (0,1) (0,1))) * hσ
    have := is_const_of_deriv_eq_zero (fun s => (H s).differentiableAt) (fun s => (H s).deriv) s 0
    simpa using this
  let P : ℝ → ℝ := fun z => ut (0,z) + ux (0,z)
  let Q : ℝ → ℝ := fun z => ut (0,z) - ux (0,z)
  have wP : ∀ s y : ℝ, ut (s,y) + ux (s,y) = P (y+s) := fun s y => by
    have := trans 1 (by norm_num) (y+s) s
    simpa [P] using this
  have wQ : ∀ s y : ℝ, ut (s,y) - ux (s,y) = Q (y-s) := fun s y => by
    have := trans (-1) (by norm_num) (y-s) s
    simpa [Q, ← sub_eq_add_neg] using this
  have cut : ∀ v : ℝ × ℝ, Continuous (fun z : ℝ => fderiv ℝ U (0,z) v) := fun v =>
    (hD.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have cP : Continuous P := (cut _).add (cut _)
  have cQ : Continuous Q := (cut _).sub (cut _)
  constructor
  · intro t _
    have E : coneEnergy u x0 T = fun t => (1/4) * (((∫ y in (0:ℝ)..(x0+T), P y^2) - ∫ y in (0:ℝ)..(x0-T+2*t), P y^2)
        + ((∫ y in (0:ℝ)..(x0+T-2*t), Q y^2) - ∫ y in (0:ℝ)..(x0-T), Q y^2)) := by
      funext t
      unfold coneEnergy
      have h : ∀ y, (deriv (fun s => u s y) t) ^ 2 + (deriv (fun z => u t z) y) ^ 2
          = (1/2) * (P (y+t)^2 + Q (y-t)^2) := fun y => by
        rw [e1, e2, ← wP, ← wQ]; ring
      simp only [h]
      have i1 : IntervalIntegrable (fun y => P (y+t)^2) volume (x0 - (T - t)) (x0 + (T - t)) :=
        ((cP.comp (continuous_id.add continuous_const)).pow 2).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun y => Q (y-t)^2) volume (x0 - (T - t)) (x0 + (T - t)) :=
        ((cQ.comp (continuous_id.sub continuous_const)).pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_comp_add_right (fun y => P y^2),
        intervalIntegral.integral_comp_sub_right (fun y => Q y^2),
        ← split (fun y => P y^2) (cP.pow 2), ← split (fun y => Q y^2) (cQ.pow 2)]
      have a1 : x0 - (T - t) + t = x0-T+2*t := by ring
      have a2 : x0 + (T - t) + t = x0+T := by ring
      have a3 : x0 - (T - t) - t = x0-T := by ring
      have a4 : x0 + (T - t) - t = x0+T-2*t := by ring
      rw [a1, a2, a3, a4]; ring
    rw [E, e1, e2, e1, e2, wQ, wP]
    have a3 : x0 + (T - t) - t = x0+T-2*t := by ring
    have a4 : x0 - (T - t) + t = x0-T+2*t := by ring
    rw [a3, a4]
    have A := (prim (fun y => P y^2) (cP.pow 2) (x0-T+2*t)).comp t (((hasDerivAt_id t).const_mul 2).const_add (x0-T))
    have B := (prim (fun y => Q y^2) (cQ.pow 2) (x0+T-2*t)).comp t (((hasDerivAt_id t).const_mul 2).const_sub (x0+T))
    refine (((A.const_sub _).add (B.sub_const _)).const_mul (1/4)).congr_deriv ?_
    ring
  · intro h0
    have hx : ∀ y ∈ Set.Ioo (x0 - T) (x0 + T), ux (0,y) = 0 := fun y hy => by
      rw [← e2]
      have : (fun z => u 0 z) =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        exact (h0 z (Set.Ioo_subset_Icc_self hz)).1
      rw [this.deriv_eq]; simp
    have hx' : ∀ y ∈ Set.Icc (x0 - T) (x0 + T), ux (0,y) = 0 := by
      have hc : IsClosed {y : ℝ | ux (0,y) = 0} := isClosed_eq (cut _) continuous_const
      have := hc.closure_subset_iff.2 (show Set.Ioo (x0 - T) (x0 + T) ⊆ _ from hx)
      rw [closure_Ioo (by linarith)] at this
      exact this
    have ht : ∀ y ∈ Set.Icc (x0 - T) (x0 + T), ut (0,y) = 0 := fun y hy => by
      rw [← e1]; exact (h0 y hy).2
    have z : ∀ s ∈ Set.Icc (0:ℝ) T, ut (s, x0) = 0 := fun s hs => by
      have m1 : x0 + s ∈ Set.Icc (x0 - T) (x0 + T) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have m2 : x0 - s ∈ Set.Icc (x0 - T) (x0 + T) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have a := wP s x0
      have b := wQ s x0
      simp only [P, ht _ m1, hx' _ m1] at a
      simp only [Q, ht _ m2, hx' _ m2] at b
      linarith
    have := constant_of_has_deriv_right_zero (f := fun s => u s x0) (a := 0) (b := T)
      (fun s _ => (du1 s x0).continuousAt.continuousWithinAt)
      (fun s hs => by
        have := (du1 s x0).hasDerivWithinAt (s := Set.Ici s)
        rwa [z s (Set.Ico_subset_Icc_self hs)] at this) T (Set.right_mem_Icc.2 hT.le)
    rw [this]
    exact (h0 x0 ⟨by linarith, by linarith⟩).1

end OMA_H_S

open OMA.S_mo_214502 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_214502.main := by
  refine ⟨mode, ?_, ?_, ?_, ?_, fun u x0 T hT hu hw => energy u x0 T hT hu hw⟩
  · intro t x y ht h
    unfold riesz1D at h
    split_ifs at h with c
    · exact sq_le_sq' (abs_le.1 c).1 (abs_le.1 c).2
    · exact absurd rfl h
  · intro f hf
    refine ⟨fun x => by simp [dalembert], fun x => ?_, fun t x => wave f hf t x⟩
    rw [(dt f hf.continuous x 0).deriv]; simp; ring
  · intro t x y _ hx hy
    constructor
    · simp [rieszHalf1D, riesz1D, abs_of_nonneg hy]
    · intro h
      have key : |x - y| ≤ t := by
        by_contra c
        apply h
        have : ¬ x + y ≤ t := fun d => c (le_trans (abs_le.2 ⟨by linarith, by linarith⟩) d)
        simp [rieszHalf1D, riesz1D, c, this]
      exact sq_le_sq' (abs_le.1 key).1 (abs_le.1 key).2
  · intro f hf _ hodd
    have hc := hf.continuous
    have z : ∀ a : ℝ, ∫ y in (-a)..a, f y = 0 := fun a => by
      have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
      simp only [hodd, neg_neg, intervalIntegral.integral_neg] at h
      linarith
    refine ⟨fun t => by simp [dalembert, z], fun x => by simp [dalembert], fun x => ?_,
      fun t x => ⟨rfl, fun _ _ => ?_⟩⟩
    · rw [(dt f hc x 0).deriv]; simp; ring
    · rcases le_total 0 (x - t) with c | c
      · rw [abs_of_nonneg c]
      · rw [abs_of_nonpos c, ← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (x-t) (-(x-t))) (hc.intervalIntegrable _ (x+t))]
        have := z (-(x-t))
        rw [neg_neg] at this
        rw [this, zero_add]
