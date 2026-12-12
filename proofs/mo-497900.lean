import OMAStatements.S_mo_497900
import Mathlib

-- Credit: @pankajarm

open Filter Asymptotics
open scoped ContDiff Topology

namespace OMA.S_mo_497900

lemma secant_deriv {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {c q : ℝ → E} {t : ℝ} (hq : WeakPlot q) (hcq : ∀ s : ℝ, c (t + s) = c t + s • q s)
    (ℓ : E →L[ℝ] ℝ) : HasDerivAt (fun s => ℓ (c s)) (ℓ (q 0)) t := by
  have hQ : HasDerivAt (fun s => ℓ (q s)) (deriv (fun s => ℓ (q s)) 0) 0 :=
    ((hq ℓ).differentiable (by simp) 0).hasDerivAt
  have h1 : HasDerivAt (fun s => ℓ (c t) + s * ℓ (q s)) (ℓ (q 0)) 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).mul hQ).const_add (ℓ (c t))
    simpa using this
  have h2 : HasDerivAt (fun x => ℓ (c t) + (x - t) * ℓ (q (x - t))) (ℓ (q 0)) t := by
    have := HasDerivAt.comp_sub_const t t (by rwa [sub_self])
    simpa using this
  convert h2 using 1
  funext x
  have := hcq (x - t)
  rw [add_sub_cancel] at this
  rw [this, map_add, map_smul, smul_eq_mul]

lemma deriv_exists {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [SeparatingDual ℝ E] (hE : HasSmoothSecants E) (c : ℝ → E) (hc : WeakPlot c) :
    ∃ v : ℝ → E, WeakPlot v ∧ IsCurveDerivative c v ∧ (∀ w, IsCurveDerivative c w ↔ w = v) := by
  choose q hq hcq using hE c hc
  have hv : IsCurveDerivative c (fun t => q t 0) := fun t ℓ => secant_deriv (hq t) (hcq t) ℓ
  refine ⟨fun t => q t 0, ?_, hv, ?_⟩
  · intro ℓ
    have e : (fun t => ℓ (q t 0)) = deriv (fun s => ℓ (c s)) := by
      funext t; exact (hv t ℓ).deriv.symm
    rw [e]
    exact (contDiff_infty_iff_deriv.1 (hc ℓ)).2
  · intro w
    constructor
    · intro hw
      funext t
      rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
      intro ℓ
      exact (hw t ℓ).unique (hv t ℓ)
    · rintro rfl; exact hv


lemma diff_lin {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {U : Set E} {φ : E → ℝ} (hφ : PlotSmooth U φ) {p : E} (hp : p ∈ U) (x y : E) (a : ℝ) :
    differential φ p (a • x + y) = a * differential φ p x + differential φ p y := by
  set P : ℝ × ℝ → E := fun z => p + z.1 • x + z.2 • y with hPdef
  have wp : WeakPlot P := by
    intro ℓ; simp only [P, map_add, map_smul, smul_eq_mul]; fun_prop
  have hd : ContDiffAt ℝ ∞ (fun z => φ (P z)) 0 := hφ P wp 0 (by simpa [P] using hp)
  have hL : HasFDerivAt (fun z => φ (P z)) (fderiv ℝ (fun z => φ (P z)) 0) 0 :=
    (hd.differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ (fun z => φ (P z)) 0
  have dir : ∀ α β : ℝ, deriv (fun s : ℝ => φ (P (s * α, s * β))) 0 = L (α, β) := by
    intro α β
    have hγ : HasDerivAt (fun s : ℝ => (s * α, s * β)) (α, β) 0 :=
      (hasDerivAt_mul_const α).prodMk (hasDerivAt_mul_const β)
    have h0 : ((0:ℝ) * α, (0:ℝ) * β) = 0 := by simp
    exact (hL.comp_hasDerivAt_of_eq (x := 0) hγ h0.symm).deriv
  have e1 : differential φ p (a • x + y) = L (a, 1) := by
    rw [← dir]; unfold differential; congr 1; funext s; simp only [P]; congr 1; module
  have e2 : differential φ p x = L (1, 0) := by
    rw [← dir]; unfold differential; congr 1; funext s; simp only [P]; congr 1; module
  have e3 : differential φ p y = L (0, 1) := by
    rw [← dir]; unfold differential; congr 1; funext s; simp only [P]; congr 1; module
  rw [e1, e2, e3, show ((a, 1) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by simp,
    map_add, map_smul, smul_eq_mul]


lemma accel_eq {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [SeparatingDual ℝ E] {c q r v b : ℝ → E} (hr : WeakPlot r)
    (hcq : ∀ s : ℝ, c s = c 0 + s • q s) (hqr : ∀ s : ℝ, q s = q 0 + s • r s)
    (hv : IsCurveDerivative c v) (hb : IsCurveDerivative v b) : b 0 = (2 : ℝ) • r 0 := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro ℓ
  set R : ℝ → ℝ := fun t => ℓ (r t) with hRdef
  have hRs : ContDiff ℝ ∞ R := hr ℓ
  have hRd : ∀ t, HasDerivAt R (deriv R t) t := fun t =>
    (hRs.differentiable (by simp) t).hasDerivAt
  have hR2 : HasDerivAt (deriv R) (deriv (deriv R) 0) 0 :=
    (((contDiff_infty_iff_deriv.1 hRs).2).differentiable (by simp) 0).hasDerivAt
  have hcexp : (fun t => ℓ (c t)) = fun t => ℓ (c 0) + t * ℓ (q 0) + t ^ 2 * R t := by
    funext t
    rw [hcq t, hqr t]
    simp only [map_add, map_smul, smul_eq_mul, hRdef]; ring
  have hder : ∀ t, HasDerivAt (fun t => ℓ (c t)) (ℓ (q 0) + (2 * t * R t + t ^ 2 * deriv R t)) t := by
    intro t
    rw [hcexp]
    have := (((hasDerivAt_id' t).mul_const (ℓ (q 0))).const_add (ℓ (c 0))).add
      ((hasDerivAt_pow 2 t).mul (hRd t))
    refine this.congr_deriv ?_
    simp
  have hvt : (fun t => ℓ (v t)) = fun t => ℓ (q 0) + (2 * t * R t + t ^ 2 * deriv R t) := by
    funext t; exact (hv t ℓ).unique (hder t)
  have h2 : HasDerivAt (fun t => ℓ (q 0) + (2 * t * R t + t ^ 2 * deriv R t)) (2 * R 0) 0 := by
    have := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul (hRd 0)).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul hR2)).const_add (ℓ (q 0))
    refine this.congr_deriv ?_
    simp
  have h3 := hb 0 ℓ
  rw [hvt] at h3
  rw [h3.unique h2, map_smul, smul_eq_mul]


lemma taylor_two (k : ℝ → ℝ) (hk : ContDiffAt ℝ ∞ k 0) :
    (fun t => k t - (k 0 + t * deriv k 0 + t ^ 2 / 2 * deriv (deriv k) 0)) =o[𝓝 0]
      (fun t : ℝ => t ^ 2) := by
  obtain ⟨u, hu, hk2⟩ := hk.contDiffOn (m := ((2 : ℕ) : ℕ∞ω)) (WithTop.coe_le_coe.2 le_top)
    (by simp)
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  have hf : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω) k (Metric.ball 0 ε) := hk2.mono hεu
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball_self hε
  have ht := taylor_isLittleO (convex_ball (0 : ℝ) ε) h0 hf
  rw [Metric.isOpen_ball.nhdsWithin_eq h0] at ht
  have e1 : iteratedDerivWithin 1 k (Metric.ball 0 ε) 0 = deriv k 0 := by
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0, iteratedDeriv_one]
  have e2 : iteratedDerivWithin 2 k (Metric.ball 0 ε) 0 = deriv (deriv k) 0 := by
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have ev : ∀ x, taylorWithinEval k 2 (Metric.ball 0 ε) 0 x =
      k 0 + x * deriv k 0 + x ^ 2 / 2 * deriv (deriv k) 0 := by
    intro x
    rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval]
    simp only [zero_add, Nat.reduceAdd, e1, e2, sub_zero, smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      Nat.cast_zero, pow_one]
    ring
  refine ht.congr (fun x => ?_) (fun x => by ring)
  rw [ev]


end OMA.S_mo_497900

open OMA.S_mo_497900 in
theorem OMA.solution : type_of% @OMA.S_mo_497900.main := by
  intro E _ _ _ _ hE U hU φ hφ Γ c hc hp
  obtain ⟨v, hvw, hvd, hvu⟩ := deriv_exists hE c hc
  obtain ⟨b, hbw, hbd, hbu⟩ := deriv_exists hE v hvw
  refine ⟨v, b, hvu, hbu, ?_⟩
  obtain ⟨q, hq, hcq0⟩ := hE c hc 0
  obtain ⟨r, hr, hqr0⟩ := hE q hq 0
  have hcq : ∀ s, c s = c 0 + s • q s := fun s => by simpa using hcq0 s
  have hqr : ∀ s, q s = q 0 + s • r s := fun s => by simpa using hqr0 s
  have hv0 : v 0 = q 0 := by
    rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]; intro ℓ
    exact (hvd 0 ℓ).unique (secant_deriv hq hcq0 ℓ)
  have hb0 : b 0 = (2:ℝ) • r 0 := accel_eq hr hcq hqr hvd hbd
  set c0 := c 0 with hc0
  set v0 := v 0 with hv0def
  set k : ℝ → ℝ := fun t => φ (c0 + t • v0) with hkdef
  have hk : ContDiffAt ℝ ∞ k 0 := hφ (fun t : ℝ => c0 + t • v0)
    (by intro ℓ; simp only [map_add, map_smul, smul_eq_mul]; fun_prop) 0 (by simpa using hp)
  have hhess : differential (fun x => differential φ x v0) c0 v0 = deriv (deriv k) 0 := by
    unfold differential; congr 1; funext s
    have : (fun u : ℝ => φ (c0 + s • v0 + u • v0)) = fun u => k (u + s) := by
      funext u; simp only [hkdef]; congr 1; module
    show deriv (fun u : ℝ => φ (c0 + s • v0 + u • v0)) 0 = _
    rw [this, deriv_comp_add_const, zero_add]
  have hd1 : differential φ c0 v0 = deriv k 0 := rfl
  set P : ℝ × ℝ → E := fun z => c0 + z.1 • v0 + z.2 • r z.1 with hPdef
  have wp : WeakPlot P := by
    intro ℓ; simp only [P, map_add, map_smul, smul_eq_mul]
    have := hr ℓ
    exact (contDiff_const.add (contDiff_fst.mul contDiff_const)).add
      (contDiff_snd.mul (this.comp contDiff_fst))
  have hΨ : ContDiffAt ℝ ∞ (fun z => φ (P z)) 0 := hφ P wp 0 (by simpa [P] using hp)
  have hS := hΨ.hasStrictFDerivAt (by simp)
  set L := fderiv ℝ (fun z => φ (P z)) 0 with hLdef
  have hL : HasFDerivAt (fun z => φ (P z)) L 0 := hS.hasFDerivAt
  rw [hasStrictFDerivAt_iff_isLittleO] at hS
  have hT : Tendsto (fun t : ℝ => (((t, t ^ 2) : ℝ × ℝ), ((t, 0) : ℝ × ℝ))) (𝓝 0)
      (𝓝 ((0 : ℝ × ℝ), (0 : ℝ × ℝ))) := by
    have : Continuous (fun t : ℝ => (((t, t ^ 2) : ℝ × ℝ), ((t, 0) : ℝ × ℝ))) := by fun_prop
    convert this.tendsto 0 using 2
    simp; rfl
  have h1 := hS.comp_tendsto hT
  have h1a : (fun t : ℝ => φ (P (t, t ^ 2)) - φ (P (t, 0)) - t ^ 2 * L (0, 1)) =o[𝓝 0]
      (fun t : ℝ => (((t, t ^ 2) : ℝ × ℝ) - (t, 0))) := by
    refine h1.congr (fun t => ?_) (fun t => rfl)
    simp only [Function.comp]
    rw [show ((t, t ^ 2) : ℝ × ℝ) - (t, 0) = t ^ 2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_smul, smul_eq_mul]
  have h1' : (fun t : ℝ => φ (P (t, t ^ 2)) - φ (P (t, 0)) - t ^ 2 * L (0, 1)) =o[𝓝 0]
      (fun t : ℝ => t ^ 2) := by
    refine h1a.trans_isBigO ?_
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    simp [Prod.norm_def]; positivity
  have hL01 : differential φ c0 (r 0) = L (0, 1) := by
    have hγ : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' 0)
    have := (hL.comp_hasDerivAt_of_eq (x := 0) hγ rfl).deriv
    rw [← this]; unfold differential; congr 1; funext s; simp [P]
  have hPc : ∀ t, P (t, t ^ 2) = c t := by
    intro t; simp only [P]; rw [hcq t, hqr t, ← hv0]; module
  have hP0 : ∀ t, φ (P (t, 0)) = k t := by
    intro t; show φ (c0 + t • v0 + (0:ℝ) • r t) = φ (c0 + t • v0); simp
  have hk0 : k 0 = φ c0 := by simp [k]
  have hlin : differential φ c0 (covariantAcceleration Γ c0 v0 (b 0)) =
      2 * differential φ c0 (r 0) + differential φ c0 (Γ c0 v0 v0) := by
    unfold covariantAcceleration; rw [hb0]; exact diff_lin hφ hp _ _ 2
  have hsum := h1'.add (taylor_two k hk)
  refine hsum.congr (fun t => ?_) (fun t => rfl)
  simp only [covariantHessian, hlin, hhess, hd1, hPc, hP0, hk0, ← hL01]
  ring

