import OMAStatements.S_mo_265852
import Mathlib

namespace OMA.W3005.F

open OMA.S_mo_265852
open scoped ContDiff
open MeasureTheory

theorem one_le_inf : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem two_le_inf : (2 : WithTop ℕ∞) ≤ ∞ := by
  have : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  simpa using this

theorem inf_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by
  intro h
  have := one_le_inf
  rw [h] at this
  exact absurd this (by norm_num)

theorem key {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : Plane × ℝ → F) (hg : ContDiff ℝ ∞ g) (e₀ : Plane) :
    HasFDerivAt (fun e => ∫ τ in (0:ℝ)..1, g (e, τ))
      (∫ τ in (0:ℝ)..1, (fderiv ℝ g (e₀, τ)).comp (ContinuousLinearMap.inl ℝ Plane ℝ)) e₀ := by
  set D : Plane × ℝ → (Plane →L[ℝ] F) :=
    fun q => (fderiv ℝ g q).comp (ContinuousLinearMap.inl ℝ Plane ℝ) with hDdef
  have hDc : Continuous D := (hg.continuous_fderiv inf_ne_zero).clm_comp continuous_const
  have hK : IsCompact (Metric.closedBall e₀ 1 ×ˢ Set.Icc (0:ℝ) 1) :=
    (isCompact_closedBall e₀ 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hDc.continuousOn
  have hdiff : ∀ e τ, HasFDerivAt (fun e => g (e, τ)) (D (e, τ)) e := by
    intro e τ
    have h1 : HasFDerivAt (fun e : Plane => (e, τ)) (ContinuousLinearMap.inl ℝ Plane ℝ) e :=
      (hasFDerivAt_id e).prodMk (hasFDerivAt_const τ e)
    exact (hg.differentiable inf_ne_zero (e, τ)).hasFDerivAt.comp e h1
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun e τ => g (e, τ)) (F' := fun e τ => D (e, τ)) (bound := fun _ => C)
    (s := Metric.ball e₀ 1) (Metric.ball_mem_nhds e₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall (fun e =>
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact (hg.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  · exact (hDc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ht x hx => hC (x, t) ⟨Metric.ball_subset_closedBall hx, ?_⟩)
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact Set.Ioc_subset_Icc_self ht
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun t _ x _ => hdiff x t)

theorem paramP : ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : Plane × ℝ → F), ContDiff ℝ ∞ g →
      ContDiff ℝ n (fun e => ∫ τ in (0:ℝ)..1, g (e, τ)) := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ g hg
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun e τ => g (e, τ)) hg.continuous 0 1
  | succ n ih =>
    intro F _ _ _ g hg
    let D : Plane × ℝ → (Plane →L[ℝ] F) :=
      fun q => (fderiv ℝ g q).comp (ContinuousLinearMap.inl ℝ Plane ℝ)
    have hD : ContDiff ℝ ∞ D := ((contDiff_infty_iff_fderiv.1 hg).2).clm_comp contDiff_const
    have hfd : fderiv ℝ (fun e => ∫ τ in (0:ℝ)..1, g (e, τ)) =
        fun e => ∫ τ in (0:ℝ)..1, D (e, τ) := funext fun e => (key g hg e).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun e => (key g hg e).differentiableAt, ?_, ?_⟩
    · intro h
      exact absurd h (by simp)
    · rw [hfd]
      exact ih (Plane →L[ℝ] F) D hD

theorem paramInf (g : Plane × ℝ → ℂ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun e => ∫ τ in (0:ℝ)..1, g (e, τ)) :=
  contDiff_infty.2 fun n => paramP n ℂ g hg


abbrev Sm (f : Coeff) : Prop := ContDiff ℝ ∞ f

theorem Sm.diff {f : Coeff} (hf : Sm f) : Differentiable ℝ f := hf.differentiable inf_ne_zero

theorem Sm.Dx {f : Coeff} (hf : Sm f) : Sm (dx f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

theorem Sm.Dy {f : Coeff} (hf : Sm f) : Sm (dy f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

theorem hasDerivAt_x {f : Coeff} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun t => f (t, y)) (dx f (x, y)) x := by
  have h1 : HasDerivAt (fun t : ℝ => ((t, y) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (hf (x, y)).hasFDerivAt.comp_hasDerivAt x h1

theorem hasDerivAt_y {f : Coeff} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun t => f (x, t)) (dy f (x, y)) y := by
  have h1 : HasDerivAt (fun t : ℝ => ((x, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (hf (x, y)).hasFDerivAt.comp_hasDerivAt y h1

theorem dx_eq {f : Coeff} (hf : Differentiable ℝ f) {x y : ℝ} {c : ℂ}
    (h : HasDerivAt (fun t => f (t, y)) c x) : dx f (x, y) = c :=
  (hasDerivAt_x hf x y).unique h

theorem dy_eq {f : Coeff} (hf : Differentiable ℝ f) {x y : ℝ} {c : ℂ}
    (h : HasDerivAt (fun t => f (x, t)) c y) : dy f (x, y) = c :=
  (hasDerivAt_y hf x y).unique h

theorem const_of_deriv {φ : ℝ → ℂ} (h : ∀ t, HasDerivAt φ 0 t) (a b : ℝ) : φ a = φ b :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) a b


theorem dx_add {f g : Coeff} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dx (f + g) = dx f + dx g := by
  funext p
  have e : fderiv ℝ (f + g) p = fderiv ℝ f p + fderiv ℝ g p :=
    ((hf p).hasFDerivAt.add (hg p).hasFDerivAt).fderiv
  simp only [dx, e, _root_.add_apply, Pi.add_apply]

theorem dy_add {f g : Coeff} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dy (f + g) = dy f + dy g := by
  funext p
  have e : fderiv ℝ (f + g) p = fderiv ℝ f p + fderiv ℝ g p :=
    ((hf p).hasFDerivAt.add (hg p).hasFDerivAt).fderiv
  simp only [dy, e, _root_.add_apply, Pi.add_apply]

theorem dx_sub {f g : Coeff} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dx (f - g) = dx f - dx g := by
  funext p
  have e : fderiv ℝ (f - g) p = fderiv ℝ f p - fderiv ℝ g p :=
    ((hf p).hasFDerivAt.sub (hg p).hasFDerivAt).fderiv
  simp only [dx, e, _root_.sub_apply, Pi.sub_apply]

theorem dy_sub {f g : Coeff} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dy (f - g) = dy f - dy g := by
  funext p
  have e : fderiv ℝ (f - g) p = fderiv ℝ f p - fderiv ℝ g p :=
    ((hf p).hasFDerivAt.sub (hg p).hasFDerivAt).fderiv
  simp only [dy, e, _root_.sub_apply, Pi.sub_apply]

theorem dx_zero : dx (0 : Coeff) = 0 := by
  funext p
  simp [dx]

theorem dy_zero : dy (0 : Coeff) = 0 := by
  funext p
  simp [dy]

theorem dx_neg {f : Coeff} (hf : Differentiable ℝ f) : dx (-f) = -dx f := by
  have := dx_sub (differentiable_const (0 : ℂ)) hf
  rw [show ((fun _ => (0 : ℂ)) : Coeff) = 0 from rfl, zero_sub, dx_zero, zero_sub] at this
  exact this

theorem Sm.add {f g : Coeff} (hf : Sm f) (hg : Sm g) : Sm (f + g) := ContDiff.add hf hg
theorem Sm.sub {f g : Coeff} (hf : Sm f) (hg : Sm g) : Sm (f - g) := ContDiff.sub hf hg

theorem A_add {f g : Coeff} (hf : Sm f) (hg : Sm g) : A (f + g) = A f + A g := by
  simp only [A]
  rw [dx_add hf.diff hg.diff, dy_add hf.diff hg.diff, dx_add hf.Dx.diff hg.Dx.diff,
    dy_add hf.Dy.diff hg.Dy.diff]
  abel

theorem A_sub {f g : Coeff} (hf : Sm f) (hg : Sm g) : A (f - g) = A f - A g := by
  simp only [A]
  rw [dx_sub hf.diff hg.diff, dy_sub hf.diff hg.diff, dx_sub hf.Dx.diff hg.Dx.diff,
    dy_sub hf.Dy.diff hg.Dy.diff]
  abel

theorem B_add {f g : Coeff} (hf : Sm f) (hg : Sm g) : B (f + g) = B f + B g := by
  simp only [B]
  rw [dy_add hf.diff hg.diff, dx_add hf.Dy.diff hg.Dy.diff]

theorem B_sub {f g : Coeff} (hf : Sm f) (hg : Sm g) : B (f - g) = B f - B g := by
  simp only [B]
  rw [dy_sub hf.diff hg.diff, dx_sub hf.Dy.diff hg.Dy.diff]


theorem comm {f : Coeff} (hf : Sm f) : dx (dy f) = dy (dx f) := by
  funext p
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    ((contDiff_infty_iff_fderiv.1 hf).2).differentiable inf_ne_zero
  have e1 : ∀ v w : Plane, fderiv ℝ (fun q => fderiv ℝ f q w) p v =
      fderiv ℝ (fderiv ℝ f) p v w := by
    intro v w
    rw [fderiv_clm_apply (hd p) (differentiableAt_const w)]
    simp
  have hs := (hf.contDiffAt (x := p)).isSymmSndFDerivAt (n := ∞) (by simpa using two_le_inf)
  show fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) =
    fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [e1, e1]
  exact hs _ _

theorem AB_comm {f : Coeff} (hf : Sm f) : A (B f) = B (A f) := by
  simp only [A, B]
  rw [dy_sub hf.Dx.Dx.diff hf.Dy.Dy.diff, dx_sub hf.Dx.Dx.Dy.diff hf.Dy.Dy.Dy.diff]
  congr 1
  · rw [comm hf, comm hf.Dx]
  · rw [comm hf.Dy.Dy, comm hf.Dy]


theorem constX {g : Coeff} (hg : Differentiable ℝ g) (h : dx g = 0) (x y : ℝ) :
    g (x, y) = g (0, y) := by
  apply const_of_deriv (φ := fun t => g (t, y))
  intro t
  have := hasDerivAt_x hg t y
  rwa [h] at this

theorem constY {g : Coeff} (hg : Differentiable ℝ g) (h : dy g = 0) (x y : ℝ) :
    g (x, y) = g (x, 0) := by
  apply const_of_deriv (φ := fun t => g (x, t))
  intro t
  have := hasDerivAt_y hg x t
  rwa [h] at this

theorem kerB {f : Coeff} (hf : Sm f) (h : B f = 0) (x y : ℝ) :
    f (x, y) = f (x, 0) + f (0, y) - f (0, 0) := by
  have hR := constX hf.Dy.diff h
  have := const_of_deriv (φ := fun t => f (x, t) - f (0, t)) (fun t => by
    have h1 := (hasDerivAt_y hf.diff x t).sub (hasDerivAt_y hf.diff 0 t)
    rwa [hR x t, sub_self] at h1) y 0
  linear_combination this

theorem indepY_dy {g : Coeff} (hg : Differentiable ℝ g) (h : ∀ x y, g (x, y) = g (x, 0)) :
    dy g = 0 := by
  funext ⟨x, y⟩
  apply dy_eq hg
  have : (fun t => g (x, t)) = fun _ => g (x, 0) := funext fun t => h x t
  rw [this]
  exact hasDerivAt_const y _

theorem indepX_dx {g : Coeff} (hg : Differentiable ℝ g) (h : ∀ x y, g (x, y) = g (0, y)) :
    dx g = 0 := by
  funext ⟨x, y⟩
  apply dx_eq hg
  have : (fun t => g (t, y)) = fun _ => g (0, y) := funext fun t => h t y
  rw [this]
  exact hasDerivAt_const x _


noncomputable def Px (h : Coeff) : Coeff := fun p => ∫ s in (0:ℝ)..p.1, h (s, p.2)
noncomputable def Py (h : Coeff) : Coeff := fun p => ∫ s in (0:ℝ)..p.2, h (p.1, s)

theorem Px_eq (h : Coeff) (p : Plane) :
    Px h p = p.1 • ∫ τ in (0:ℝ)..1, h (p.1 * τ, p.2) := by
  have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun s => h (s, p.2)) p.1
  simp only [mul_zero, mul_one] at this
  rw [this]
  rfl

theorem Py_eq (h : Coeff) (p : Plane) :
    Py h p = p.2 • ∫ τ in (0:ℝ)..1, h (p.1, p.2 * τ) := by
  have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun s => h (p.1, s)) p.2
  simp only [mul_zero, mul_one] at this
  rw [this]
  rfl

theorem Sm.PX {h : Coeff} (hh : Sm h) : Sm (Px h) := by
  have e : Px h = fun p => p.1 • ∫ τ in (0:ℝ)..1, h (p.1 * τ, p.2) := funext (Px_eq h)
  rw [e]
  apply ContDiff.smul contDiff_fst
  apply paramInf (fun q : Plane × ℝ => h (q.1.1 * q.2, q.1.2))
  exact hh.comp (((contDiff_fst.comp contDiff_fst).mul contDiff_snd).prodMk
    (contDiff_snd.comp contDiff_fst))

theorem Sm.PY {h : Coeff} (hh : Sm h) : Sm (Py h) := by
  have e : Py h = fun p => p.2 • ∫ τ in (0:ℝ)..1, h (p.1, p.2 * τ) := funext (Py_eq h)
  rw [e]
  apply ContDiff.smul contDiff_snd
  apply paramInf (fun q : Plane × ℝ => h (q.1.1, q.1.2 * q.2))
  exact hh.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))

theorem dx_Px {h : Coeff} (hh : Sm h) : dx (Px h) = h := by
  funext ⟨x, y⟩
  apply dx_eq hh.PX.diff
  exact ((hh.continuous.comp (continuous_id.prodMk continuous_const)).integral_hasStrictDerivAt
    0 x).hasDerivAt

theorem dy_Py {h : Coeff} (hh : Sm h) : dy (Py h) = h := by
  funext ⟨x, y⟩
  apply dy_eq hh.PY.diff
  exact ((hh.continuous.comp (continuous_const.prodMk continuous_id)).integral_hasStrictDerivAt
    0 y).hasDerivAt

theorem Px_indepY {g : Coeff} (h : ∀ x y, g (x, y) = g (x, 0)) (x y : ℝ) :
    Px g (x, y) = Px g (x, 0) := by
  show (∫ s in (0:ℝ)..x, g (s, y)) = ∫ s in (0:ℝ)..x, g (s, 0)
  congr 1
  funext s
  exact h s y

theorem Py_indepX {g : Coeff} (h : ∀ x y, g (x, y) = g (0, y)) (x y : ℝ) :
    Py g (x, y) = Py g (0, y) := by
  show (∫ s in (0:ℝ)..y, g (x, s)) = ∫ s in (0:ℝ)..y, g (0, s)
  congr 1
  funext s
  exact h x s


theorem hasDerivAt_ofReal (t : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := by
  simpa using (hasDerivAt_id' t).ofReal_comp

theorem hd_of {φ ψ : ℝ → ℂ} {a b : ℂ} {t : ℝ} (h : HasDerivAt ψ a t) (hf : ∀ s, φ s = ψ s)
    (hv : b = a) : HasDerivAt φ b t := by
  have : φ = ψ := funext hf
  subst this
  subst hv
  exact h

theorem linear_of {φ : ℝ → ℂ} {c : ℂ} (h : ∀ t, HasDerivAt φ c t) (x : ℝ) :
    φ x = φ 0 + (x : ℂ) * c := by
  have := const_of_deriv (φ := fun t => φ t - (t : ℂ) * c) (fun t => by
    have h1 := (h t).sub ((hasDerivAt_ofReal t).mul_const c)
    exact hd_of h1 (fun s => by simp only [Pi.sub_apply]) (by ring)) x 0
  simp only [Complex.ofReal_zero, zero_mul, sub_zero] at this
  linear_combination this

theorem quadratic_of {φ : ℝ → ℂ} {a c : ℂ} (h : ∀ t : ℝ, HasDerivAt φ (a + (t : ℂ) * c) t)
    (x : ℝ) : φ x = φ 0 + (x : ℂ) * a + (x : ℂ) ^ 2 / 2 * c := by
  have := const_of_deriv (φ := fun t => φ t - (t : ℂ) * a - (t : ℂ) ^ 2 / 2 * c) (fun t => by
    have h1 := ((h t).sub ((hasDerivAt_ofReal t).mul_const a)).sub
      ((((hasDerivAt_ofReal t).pow 2).div_const 2).mul_const c)
    exact hd_of h1
      (fun s => rfl)
      (by norm_num)) x 0
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, zero_pow two_ne_zero, zero_div] at this
  linear_combination this

theorem Sm.A {f : Coeff} (hf : Sm f) : Sm (A f) := hf.Dx.Dx.sub hf.Dy.Dy
theorem Sm.B {f : Coeff} (hf : Sm f) : Sm (B f) := hf.Dy.Dx


theorem deg0_fwd {f : Coeff} (hf : Sm f) (hA : A f = 0) (hB : B f = 0) :
    ∃ a b c d : ℂ, ∀ x y : ℝ,
      f (x, y) = a + b * x + c * y + d * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
  have hB' : dx (dy f) = 0 := hB
  have hA' : dx (dx f) = dy (dy f) := sub_eq_zero.1 hA
  have hRx := constX hf.Dy.diff hB'
  have hPy := constY hf.Dx.diff (by rw [← comm hf]; exact hB')
  have dxP : ∀ x y, dx (dx f) (x, y) = dx (dx f) (x, 0) := by
    intro x y
    apply dx_eq hf.Dx.diff
    have : (fun t => dx f (t, y)) = fun t => dx f (t, 0) := funext fun t => hPy t y
    rw [this]
    exact hasDerivAt_x hf.Dx.diff x 0
  have dyR : ∀ x y, dy (dy f) (x, y) = dy (dy f) (0, y) := by
    intro x y
    apply dy_eq hf.Dy.diff
    have : (fun t => dy f (x, t)) = fun t => dy f (0, t) := funext fun t => hRx x t
    rw [this]
    exact hasDerivAt_y hf.Dy.diff 0 y
  set κ := dx (dx f) (0, 0) with hκ
  have hP : ∀ t, HasDerivAt (fun t => dx f (t, 0)) κ t := by
    intro t
    have := hasDerivAt_x hf.Dx.diff t 0
    have e : dx (dx f) (t, 0) = κ := by
      rw [hA', dyR, ← hA']
    rwa [e] at this
  have hR : ∀ t, HasDerivAt (fun t => dy f (0, t)) κ t := by
    intro t
    have := hasDerivAt_y hf.Dy.diff 0 t
    have e : dy (dy f) (0, t) = κ := by
      rw [← hA', dxP]
    rwa [e] at this
  have hPl := linear_of hP
  have hRl := linear_of hR
  have hf0 : ∀ x, f (x, 0) = f (0, 0) + (x : ℂ) * dx f (0, 0) + (x : ℂ) ^ 2 / 2 * κ := by
    intro x
    apply quadratic_of (φ := fun t => f (t, 0))
    intro t
    have := hasDerivAt_x hf.diff t 0
    rwa [hPl t] at this
  have hfy : ∀ x y, f (x, y) = f (x, 0) + (y : ℂ) * dy f (0, 0) + (y : ℂ) ^ 2 / 2 * κ := by
    intro x y
    apply quadratic_of (φ := fun t => f (x, t))
    intro t
    have := hasDerivAt_y hf.diff x t
    rwa [hRx x t, hRl t] at this
  refine ⟨f (0, 0), dx f (0, 0), dy f (0, 0), κ / 2, fun x y => ?_⟩
  rw [hfy x y, hf0 x]
  ring

theorem deg0_bwd {f : Coeff} (hf : Sm f) {a b c d : ℂ}
    (h : ∀ x y : ℝ, f (x, y) = a + b * x + c * y + d * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) :
    A f = 0 ∧ B f = 0 := by
  have hdxf : dx f = fun p => b + 2 * d * (p.1 : ℂ) := by
    funext ⟨x, y⟩
    apply dx_eq hf.diff
    simp only [h]
    have h1 := ((((hasDerivAt_ofReal x).const_mul b).const_add a).add_const (c * (y : ℂ))).add
      ((((hasDerivAt_ofReal x).pow 2).add_const ((y : ℂ) ^ 2)).const_mul d)
    exact hd_of h1
      (fun s => rfl)
      (by norm_num; ring)
  have hdyf : dy f = fun p => c + 2 * d * (p.2 : ℂ) := by
    funext ⟨x, y⟩
    apply dy_eq hf.diff
    simp only [h]
    have h1 := ((((hasDerivAt_ofReal y).const_mul c).const_add (a + b * (x : ℂ)))).add
      (((((hasDerivAt_ofReal y).pow 2).const_add ((x : ℂ) ^ 2))).const_mul d)
    exact hd_of h1
      (fun s => rfl)
      (by norm_num; ring)
  have hxx : dx (dx f) = fun _ => 2 * d := by
    funext ⟨x, y⟩
    apply dx_eq hf.Dx.diff
    simp only [hdxf]
    have h1 := (hasDerivAt_ofReal x).const_mul (2 * d) |>.const_add b
    exact hd_of h1
      (fun s => rfl)
      (by norm_num)
  have hyy : dy (dy f) = fun _ => 2 * d := by
    funext ⟨x, y⟩
    apply dy_eq hf.Dy.diff
    simp only [hdyf]
    have h1 := (hasDerivAt_ofReal y).const_mul (2 * d) |>.const_add c
    exact hd_of h1
      (fun s => rfl)
      (by norm_num)
  have hxy : dx (dy f) = 0 := by
    funext ⟨x, y⟩
    apply dx_eq hf.Dy.diff
    simp only [hdyf]
    exact hasDerivAt_const x _
  refine ⟨?_, hxy⟩
  simp only [A, hxx, hyy, sub_self]


theorem deg1_fwd {u v : Coeff} (hu : Sm u) (hv : Sm v) (hAB : A v = B u) :
    ∃ f : Coeff, Sm f ∧ A f = u ∧ B f = v := by
  set F0 := Py (Px v) with hF0def
  have hF0 : Sm F0 := hv.PX.PY
  have hBF0 : B F0 = v := by
    simp only [B, F0]
    rw [dy_Py hv.PX, dx_Px hv]
  set u1 := u - A F0 with hu1def
  have hu1 : Sm u1 := hu.sub hF0.A
  have hBu1 : B u1 = 0 := by
    rw [hu1def, B_sub hu hF0.A, ← AB_comm hF0, hBF0, ← hAB, sub_self]
  have hdec := kerB hu1 hBu1
  set ut : Coeff := fun p => u1 (p.1, 0) with hutdef
  set hh : Coeff := fun p => u1 (0, p.2) - u1 (0, 0) with hhdef
  have hut : Sm ut := hu1.comp (contDiff_fst.prodMk contDiff_const)
  have hhh : Sm hh := (hu1.comp (contDiff_const.prodMk contDiff_snd)).sub contDiff_const
  set G1 := Px (Px ut) with hG1def
  set G2 := Py (Py hh) with hG2def
  have hG1 : Sm G1 := hut.PX.PX
  have hG2 : Sm G2 := hhh.PY.PY
  have e1 : dx (dx G1) = ut := by rw [hG1def, dx_Px hut.PX, dx_Px hut]
  have i1 : ∀ x y, G1 (x, y) = G1 (x, 0) :=
    Px_indepY (Px_indepY (fun x y => rfl))
  have e2 : dy G1 = 0 := indepY_dy hG1.diff i1
  have e3 : dy (dy G2) = hh := by rw [hG2def, dy_Py hhh.PY, dy_Py hhh]
  have i2 : ∀ x y, G2 (x, y) = G2 (0, y) :=
    Py_indepX (Py_indepX (fun x y => rfl))
  have e4 : dx G2 = 0 := indepX_dx hG2.diff i2
  have e5 : dx (Py hh) = 0 := indepX_dx hhh.PY.diff (Py_indepX (fun x y => rfl))
  have hAF1 : A (G1 - G2) = u1 := by
    rw [A_sub hG1 hG2]
    simp only [A]
    rw [e1, e2, e3, e4, dx_zero, dy_zero]
    funext ⟨x, y⟩
    simp only [Pi.sub_apply, Pi.zero_apply, hutdef, hhdef]
    rw [hdec x y]
    ring
  have hBF1 : B (G1 - G2) = 0 := by
    rw [B_sub hG1 hG2]
    simp only [B]
    rw [e2, hG2def, dy_Py hhh.PY, e5, dx_zero, sub_self]
  refine ⟨F0 + (G1 - G2), hF0.add (hG1.sub hG2), ?_, ?_⟩
  · rw [A_add hF0 (hG1.sub hG2), hAF1, hu1def]
    abel
  · rw [B_add hF0 (hG1.sub hG2), hBF0, hBF1, add_zero]

theorem aux :
    (∀ u v : Coeff, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      (degreeTwo u v = 0 ↔ ∃ f : Coeff, ContDiff ℝ ∞ f ∧ A f = u ∧ B f = v)) ∧
    (∀ w : Coeff, ContDiff ℝ ∞ w →
      ∃ u v : Coeff, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ degreeTwo u v = w) ∧
    (∀ f : Coeff, ContDiff ℝ ∞ f →
      (A f = 0 ∧ B f = 0 ↔ ∃ a b c d : ℂ, ∀ x y : ℝ,
        f (x, y) = a + b * x + c * y + d * ((x : ℂ)^2 + (y : ℂ)^2))) := by
  refine ⟨fun u v hu hv => ⟨fun h => deg1_fwd hu hv (sub_eq_zero.1 h), ?_⟩, ?_, ?_⟩
  · rintro ⟨f, hf, rfl, rfl⟩
    show A (B f) - B (A f) = 0
    rw [AB_comm hf, sub_self]
  · intro w hw
    have hnw : Sm (-w) := hw.neg
    refine ⟨Py (Px (-w)), 0, hnw.PX.PY, contDiff_const, ?_⟩
    show A 0 - B (Py (Px (-w))) = w
    simp only [A, B]
    rw [dy_Py hnw.PX, dx_Px hnw]
    simp only [dx_zero, dy_zero, sub_self, zero_sub, neg_neg]
  · intro f hf
    exact ⟨fun h => deg0_fwd hf h.1 h.2, fun ⟨a, b, c, d, h⟩ => deg0_bwd hf h⟩

end OMA.W3005.F

theorem OMA.solution : type_of% @OMA.S_mo_265852.main := OMA.W3005.F.aux
