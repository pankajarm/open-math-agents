import OMAStatements.S_mo_277201_c2
import Mathlib

open MeasureTheory intervalIntegral

namespace W4hPoincare

/-- Cauchy-Schwarz against the constant 1 -/
private lemma cs {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  set I := ∫ x in a..b, f x
  have h0 : 0 ≤ ∫ x in a..b, ((b - a) * f x - I) ^ 2 :=
    integral_nonneg hab.le fun _ _ => sq_nonneg _
  have h1 : ∫ x in a..b, ((b - a) * f x - I) ^ 2 =
      (b - a) ^ 2 * (∫ x in a..b, f x ^ 2) - 2 * (b - a) * I * I + (b - a) * I ^ 2 := by
    have e : (fun x => ((b - a) * f x - I) ^ 2) = fun x =>
        ((b - a) ^ 2 * f x ^ 2 - 2 * (b - a) * I * f x) + I ^ 2 := by funext x; ring
    rw [e, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  have h2 : 0 ≤ (b - a) * ((b - a) * (∫ x in a..b, f x ^ 2) - I ^ 2) := by
    rw [h1] at h0; nlinarith [h0]
  have := nonneg_of_mul_nonneg_right h2 (sub_pos.mpr hab)
  linarith

private lemma fub {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) {a b c d : ℝ}
    (h : a ≤ b) (h' : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [integral_of_le h, integral_of_le h']
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma abs_sub_le {v v' : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v' x) x) (hc : Continuous v')
    {R : ℝ} {x y : ℝ} (hx : x ∈ Set.Icc (-R) R) (hy : y ∈ Set.Icc (-R) R) :
    |v x - v y| ≤ ∫ z in (-R)..R, |v' z| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm]; exact this hy hx (le_of_not_ge h)
  rw [← integral_eq_sub_of_hasDerivAt (fun z _ => hv z) (hc.intervalIntegrable _ _)]
  refine (abs_integral_le_integral_abs h).trans ?_
  exact integral_mono_interval hy.1 h hx.2 (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (hc.abs.intervalIntegrable _ _)

private lemma core (R lam Lam : ℝ) (a : ℝ → ℝ) (u ux uxx ut : ℝ → ℝ → ℝ) (hR : 0 < R) (hl : 0 < lam)
    (ha : Measurable a) (hab : ∀ x ∈ Set.Icc (-R) R, lam ≤ a x ∧ a x ≤ Lam)
    (cu : Continuous fun p : ℝ × ℝ => u p.1 p.2) (cux : Continuous fun p : ℝ × ℝ => ux p.1 p.2)
    (cuxx : Continuous fun p : ℝ × ℝ => uxx p.1 p.2) (cut : Continuous fun p : ℝ × ℝ => ut p.1 p.2)
    (h1 : ∀ x t, HasDerivAt (fun z => u z t) (ux x t) x)
    (h2 : ∀ x t, HasDerivAt (fun z => ux z t) (uxx x t) x)
    (h3 : ∀ x t, HasDerivAt (fun s => u x s) (ut x t) t)
    (heq : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc (-R ^ 2) 0, ut x t = a x * uxx x t) :
    ∃ c : ℝ, ∫ t in (-R ^ 2)..0, ∫ x in (-R)..R, (u x t - c) ^ 2 ≤
      (8 + 18 * Lam ^ 2) * R ^ 2 * ∫ t in (-R ^ 2)..0, ∫ x in (-R)..R, ux x t ^ 2 := by
  have hRR : -R < R := by linarith
  have hT : -R ^ 2 < (0 : ℝ) := by have := pow_pos hR 2; linarith
  have c1 (t : ℝ) : Continuous fun x => u x t := cu.comp (by fun_prop : Continuous fun x => (x, t))
  have c2 (t : ℝ) : Continuous fun x => ux x t := cux.comp (by fun_prop : Continuous fun x => (x, t))
  have c3 (t : ℝ) : Continuous fun x => uxx x t :=
    cuxx.comp (by fun_prop : Continuous fun x => (x, t))
  have c4 (x : ℝ) : Continuous fun t => ut x t := cut.comp (by fun_prop : Continuous fun t => (x, t))
  let g : ℝ → ℝ := fun t => ∫ x in (-R)..R, |ux x t|
  have cg : Continuous g := by
    refine continuous_parametric_intervalIntegral_of_continuous' (f := fun t x => |ux x t|) ?_ _ _
    exact (cux.comp continuous_swap).abs
  let h : ℝ → ℝ := fun t => ∫ x in (-R)..R, ux x t ^ 2
  have ch : Continuous h := by
    refine continuous_parametric_intervalIntegral_of_continuous' (f := fun t x => ux x t ^ 2) ?_ _ _
    exact (cux.comp continuous_swap).pow 2
  have g0 (t) : 0 ≤ g t := integral_nonneg hRR.le fun _ _ => abs_nonneg _
  have gh (t) : g t ^ 2 ≤ 2 * R * h t := by
    have := cs (c2 t).abs hRR
    simp only [sq_abs] at this
    linarith
  -- the weight
  let p : ℝ → ℝ := fun x => (R ^ 2 - x ^ 2) * (a x)⁻¹
  have hφ : ∀ x ∈ Set.Icc (-R) R, 0 ≤ R ^ 2 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2]
  have ai : IntervalIntegrable (fun x => (a x)⁻¹) volume (-R) R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hRR.le]
    refine Measure.integrableOn_of_bounded (M := lam⁻¹) (by simp) ha.inv.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx' := hab x ⟨hx.1.le, hx.2⟩
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hl.trans_le hx'.1))]
    exact inv_anti₀ hl hx'.1
  have pi {f : ℝ → ℝ} (hf : Continuous f) :
      IntervalIntegrable (fun x => p x * f x) volume (-R) R := by
    have hc : Continuous fun x => (R ^ 2 - x ^ 2) * f x := by fun_prop
    have := ai.mul_continuousOn hc.continuousOn
    refine this.congr (fun x _ => ?_)
    simp only [p]; ring
  have p1 : IntervalIntegrable p volume (-R) R := by simpa using pi (continuous_const (y := (1 : ℝ)))
  have p0 : ∀ x ∈ Set.Icc (-R) R, 0 ≤ p x := fun x hx =>
    mul_nonneg (hφ x hx) (inv_nonneg.mpr (hl.le.trans (hab x hx).1))
  have hLam : 0 < Lam := by
    have := hab 0 ⟨by linarith, hR.le⟩; linarith
  let M := ∫ x in (-R)..R, p x
  have hM : 4 * R ^ 3 / (3 * Lam) ≤ M := by
    have e : ∫ x in (-R)..R, (R ^ 2 - x ^ 2) * Lam⁻¹ = 4 * R ^ 3 / (3 * Lam) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (by simp)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
        integral_pow]
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [← e]
    refine integral_mono_on hRR.le (by apply Continuous.intervalIntegrable; fun_prop) p1 fun x hx => ?_
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (hl.trans_le (hab x hx).1) (hab x hx).2) (hφ x hx)
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  let w : ℝ → ℝ := fun t => ∫ x in (-R)..R, p x * u x t
  -- spatial step
  have hB : ∀ x ∈ Set.Icc (-R) R, ∀ t, |M * u x t - w t| ≤ M * g t := by
    intro x hx t
    have e : M * u x t - w t = ∫ y in (-R)..R, p y * (u x t - u y t) := by
      simp only [M, w]
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub (p1.mul_const _) (pi (c1 t))]
      refine integral_congr fun y _ => ?_
      ring
    rw [e, ← intervalIntegral.integral_mul_const]
    refine (abs_integral_le_integral_abs hRR.le).trans ?_
    refine integral_mono_on hRR.le (pi (by have := c1 t; fun_prop)).abs (p1.mul_const _) fun y hy => ?_
    rw [abs_mul, abs_of_nonneg (p0 y hy)]
    exact mul_le_mul_of_nonneg_left (abs_sub_le (fun z => h1 z t) (c2 t) hx hy) (p0 y hy)
  let I := ∫ t in (-R ^ 2)..0, g t
  -- time step
  have hparts (τ : ℝ) : |∫ y in (-R)..R, (R ^ 2 - y ^ 2) * uxx y τ| ≤ 2 * R * g τ := by
    have e : ∫ y in (-R)..R, (R ^ 2 - y ^ 2) * uxx y τ = ∫ y in (-R)..R, 2 * y * ux y τ := by
      have := integral_mul_deriv_eq_deriv_mul (a := -R) (b := R) (u := fun y => R ^ 2 - y ^ 2)
        (u' := fun y => -(2 * y)) (v := fun y => ux y τ) (v' := fun y => uxx y τ)
        (fun y _ => by simpa using ((hasDerivAt_pow 2 y).const_sub (R ^ 2)))
        (fun y _ => h2 y τ) (by apply Continuous.intervalIntegrable; fun_prop)
        ((c3 τ).intervalIntegrable _ _)
      rw [this]
      simp
    rw [e, ← intervalIntegral.integral_const_mul]
    refine (abs_integral_le_integral_abs hRR.le).trans ?_
    have := c2 τ
    refine integral_mono_on hRR.le (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun y hy => ?_
    rw [abs_mul, abs_mul, abs_two]
    have : |y| ≤ R := abs_le.mpr hy
    gcongr
  have hC : ∀ t ∈ Set.Icc (-R ^ 2) 0, |w t - w 0| ≤ 2 * R * I := by
    intro t ht
    have e : w 0 - w t = ∫ τ in t..0, ∫ y in (-R)..R, (R ^ 2 - y ^ 2) * uxx y τ := by
      have cF : Continuous (Function.uncurry fun (y τ : ℝ) => (R ^ 2 - y ^ 2) * uxx y τ) := by
        have : Continuous fun q : ℝ × ℝ => (R ^ 2 - q.1 ^ 2) * uxx q.1 q.2 := by fun_prop
        exact this
      rw [← fub cF hRR.le ht.2]
      simp only [w]
      rw [← intervalIntegral.integral_sub (pi (c1 0)) (pi (c1 t))]
      refine integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hRR.le] at hy
      have hay : a y ≠ 0 := (hl.trans_le (hab y hy).1).ne'
      change p y * u y 0 - p y * u y t = _
      rw [← mul_sub, ← integral_eq_sub_of_hasDerivAt (fun τ _ => h3 y τ) ((c4 y).intervalIntegrable _ _),
        ← intervalIntegral.integral_const_mul]
      refine integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le ht.2] at hτ
      change p y * ut y τ = _
      rw [heq y hy τ ⟨ht.1.trans hτ.1, hτ.2⟩]
      simp only [p]
      field_simp
    rw [abs_sub_comm, e]
    refine (abs_integral_le_integral_abs ht.2).trans ?_
    have ci : Continuous fun τ => ∫ y in (-R)..R, (R ^ 2 - y ^ 2) * uxx y τ := by
      refine continuous_parametric_intervalIntegral_of_continuous'
        (f := fun τ y => (R ^ 2 - y ^ 2) * uxx y τ) ?_ _ _
      have : Continuous fun q : ℝ × ℝ => (R ^ 2 - q.2 ^ 2) * uxx q.2 q.1 := by
        have := cuxx.comp continuous_swap
        have h' : Continuous fun q : ℝ × ℝ => uxx q.2 q.1 := this
        fun_prop
      exact this
    calc ∫ τ in t..0, |∫ y in (-R)..R, (R ^ 2 - y ^ 2) * uxx y τ|
        ≤ ∫ τ in t..0, 2 * R * g τ := integral_mono_on ht.2 (ci.abs.intervalIntegrable _ _)
          ((cg.const_mul _).intervalIntegrable _ _) fun τ _ => hparts τ
      _ ≤ ∫ τ in (-R ^ 2)..0, 2 * R * g τ := integral_mono_interval ht.1 ht.2 le_rfl
          (Filter.Eventually.of_forall fun τ => mul_nonneg (by linarith) (g0 τ))
          ((cg.const_mul _).intervalIntegrable _ _)
      _ = 2 * R * I := intervalIntegral.integral_const_mul _ _
  let G := ∫ t in (-R ^ 2)..0, h t
  have hG : ∫ t in (-R ^ 2)..0, g t ^ 2 ≤ 2 * R * G := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on hT.le ((cg.pow 2).intervalIntegrable _ _)
      ((ch.const_mul _).intervalIntegrable _ _) fun t _ => gh t
  have hI : I ^ 2 ≤ 2 * R ^ 3 * G := by
    have h' := cs cg hT
    have := mul_le_mul_of_nonneg_left hG (pow_pos hR 2).le
    calc I ^ 2 ≤ (0 - -R ^ 2) * ∫ t in (-R ^ 2)..0, g t ^ 2 := h'
      _ ≤ _ := by linarith
  have I0 : 0 ≤ I := integral_nonneg hT.le fun t _ => g0 t
  let K := 2 * (2 * R * I / M) ^ 2
  have hK : R ^ 3 * K ≤ 9 * Lam ^ 2 * R ^ 2 * G := by
    have h5 : 2 * R * I / M ≤ 2 * R * I / (4 * R ^ 3 / (3 * Lam)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hM
    have h6 : (2 * R * I / M) ^ 2 ≤ (2 * R * I / (4 * R ^ 3 / (3 * Lam))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h5 2
    have h7 : (2 * R * I / (4 * R ^ 3 / (3 * Lam))) ^ 2 = 9 * Lam ^ 2 / (4 * R ^ 4) * I ^ 2 := by
      field_simp; ring
    rw [h7] at h6
    have h8 : 9 * Lam ^ 2 / (4 * R ^ 4) * I ^ 2 ≤ 9 * Lam ^ 2 / (4 * R ^ 4) * (2 * R ^ 3 * G) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    have h9 : R ^ 3 * (2 * (9 * Lam ^ 2 / (4 * R ^ 4) * (2 * R ^ 3 * G))) = 9 * Lam ^ 2 * R ^ 2 * G := by
      field_simp; ring
    rw [← h9]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨w 0 / M, ?_⟩
  have hpt : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc (-R ^ 2) 0,
      (u x t - w 0 / M) ^ 2 ≤ 2 * g t ^ 2 + K := by
    intro x hx t ht
    have h5 : |u x t - w 0 / M| ≤ g t + 2 * R * I / M := by
      have e : u x t - w 0 / M = ((M * u x t - w t) + (w t - w 0)) / M := by field_simp; ring
      rw [e, abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
      refine (abs_add_le _ _).trans ((add_le_add (hB x hx t) (hC t ht)).trans (le_of_eq ?_))
      field_simp
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs] at h6
    simp only [K]
    nlinarith [sq_nonneg (g t - 2 * R * I / M)]
  have cin : Continuous fun t => ∫ x in (-R)..R, (u x t - w 0 / M) ^ 2 := by
    refine continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x => (u x t - w 0 / M) ^ 2) ?_ _ _
    exact ((cu.comp continuous_swap).sub continuous_const).pow 2
  calc ∫ t in (-R ^ 2)..0, ∫ x in (-R)..R, (u x t - w 0 / M) ^ 2
      ≤ ∫ t in (-R ^ 2)..0, (4 * R * g t ^ 2 + 2 * R * K) := by
        refine integral_mono_on hT.le (cin.intervalIntegrable _ _)
          (by apply Continuous.intervalIntegrable; fun_prop) fun t ht => ?_
        have := c1 t
        calc ∫ x in (-R)..R, (u x t - w 0 / M) ^ 2 ≤ ∫ _x in (-R)..R, (2 * g t ^ 2 + K) :=
              integral_mono_on hRR.le (by apply Continuous.intervalIntegrable; fun_prop)
                (by simp) fun x hx => hpt x hx t ht
          _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ = 4 * R * (∫ t in (-R ^ 2)..0, g t ^ 2) + 2 * (R ^ 3 * K) := by
        rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by simp),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ 4 * R * (2 * R * G) + 2 * (9 * Lam ^ 2 * R ^ 2 * G) := by gcongr
    _ = (8 + 18 * Lam ^ 2) * R ^ 2 * G := by ring

/-- the mean minimises the mean square deviation -/
private lemma mean_min {u : ℝ → ℝ → ℝ} (cu : Continuous fun p : ℝ × ℝ => u p.1 p.2) {R : ℝ}
    (hR : 0 < R) (c : ℝ) :
    ∫ t in (-R ^ 2)..0, ∫ x in (-R)..R,
        (u x t - (∫ t in (-R ^ 2)..0, ∫ x in (-R)..R, u x t) / (2 * R * R ^ 2)) ^ 2 ≤
      ∫ t in (-R ^ 2)..0, ∫ x in (-R)..R, (u x t - c) ^ 2 := by
  set S := ∫ t in (-R ^ 2)..0, ∫ x in (-R)..R, u x t
  have c1 (t : ℝ) : Continuous fun x => u x t := cu.comp (by fun_prop : Continuous fun x => (x, t))
  have k1 : Continuous fun t => ∫ x in (-R)..R, u x t :=
    continuous_parametric_intervalIntegral_of_continuous' (f := fun t x => u x t)
      (cu.comp continuous_swap) _ _
  have k2 : Continuous fun t => ∫ x in (-R)..R, u x t ^ 2 :=
    continuous_parametric_intervalIntegral_of_continuous' (f := fun t x => u x t ^ 2)
      (show Continuous fun q : ℝ × ℝ => u q.2 q.1 ^ 2 from (cu.comp continuous_swap).pow 2) _ _
  have key (d : ℝ) : ∫ t in (-R ^ 2)..0, ∫ x in (-R)..R, (u x t - d) ^ 2 =
      (∫ t in (-R ^ 2)..0, ∫ x in (-R)..R, u x t ^ 2) - 2 * d * S + d ^ 2 * (2 * R * R ^ 2) := by
    have e (t : ℝ) : ∫ x in (-R)..R, (u x t - d) ^ 2 =
        (∫ x in (-R)..R, u x t ^ 2) - 2 * d * (∫ x in (-R)..R, u x t) + d ^ 2 * (2 * R) := by
      have := c1 t
      have e' : (fun x => (u x t - d) ^ 2) = fun x => (u x t ^ 2 - 2 * d * u x t) + d ^ 2 := by
        funext x; ring
      rw [e', intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by simp),
        intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by simp),
      intervalIntegral.integral_sub (k2.intervalIntegrable _ _) ((k1.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [key, key]
  have hV : 0 < 2 * R * R ^ 2 := by positivity
  have : (c ^ 2 * (2 * R * R ^ 2) - 2 * c * S) -
      ((S / (2 * R * R ^ 2)) ^ 2 * (2 * R * R ^ 2) - 2 * (S / (2 * R * R ^ 2)) * S) =
      (2 * R * R ^ 2) * (c - S / (2 * R * R ^ 2)) ^ 2 := by
    field_simp; ring
  have h2 := mul_nonneg hV.le (sq_nonneg (c - S / (2 * R * R ^ 2)))
  linarith

end W4hPoincare

open W4hPoincare in
theorem OMA.solution : type_of% @OMA.S_mo_277201_c2.main := by
  intro R lam Lam a u hR hl ha hab hu heq
  let U : ℝ × ℝ → ℝ := fun p => u p.1 p.2
  have hU : ContDiff ℝ 2 U := hu
  have hpart {V : ℝ × ℝ → ℝ} (hV : Differentiable ℝ V) (x t : ℝ) :
      HasDerivAt (fun z => V (z, t)) (fderiv ℝ V (x, t) (1, 0)) x :=
    (hV (x, t)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  have hpart' {V : ℝ × ℝ → ℝ} (hV : Differentiable ℝ V) (x t : ℝ) :
      HasDerivAt (fun s => V (x, s)) (fderiv ℝ V (x, t) (0, 1)) t :=
    (hV (x, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  let Ux : ℝ × ℝ → ℝ := fun p => fderiv ℝ U p (1, 0)
  have hdU : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hUx : ContDiff ℝ 1 Ux := hdU.clm_apply contDiff_const
  have hUxx : Continuous fun p => fderiv ℝ Ux p (1, 0) :=
    (hUx.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hUt : Continuous fun p => fderiv ℝ U p (0, 1) :=
    (hU.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have d1 := hpart (hU.differentiable (by norm_num))
  have d2 := hpart (hUx.differentiable (by norm_num))
  have d3 := hpart' (hU.differentiable (by norm_num))
  have e1 (t : ℝ) : deriv (fun z => u z t) = fun x => Ux (x, t) := funext fun x => (d1 x t).deriv
  obtain ⟨c, hc⟩ := core R lam Lam a u (fun x t => Ux (x, t)) (fun x t => fderiv ℝ Ux (x, t) (1, 0))
    (fun x t => fderiv ℝ U (x, t) (0, 1)) hR hl ha hab hU.continuous hUx.continuous hUxx hUt d1 d2 d3
    (fun x hx t ht => by
      have := heq x hx t ht
      rw [e1, (d2 x t).deriv] at this
      rw [← this]
      exact (d3 x t).deriv.symm)
  have := (mean_min hU.continuous hR c).trans hc
  simp only [OMA.S_mo_277201_c2.intQ, e1]
  exact this
