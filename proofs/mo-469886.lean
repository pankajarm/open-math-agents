import OMAStatements.S_mo_469886
import Mathlib

namespace OMA.W254

open unitInterval

noncomputable def psi (v : EuclideanSpace ℝ (Fin 2)) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

theorem psi_cont : Continuous psi := by
  unfold psi
  fun_prop

theorem psi_ne {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : psi v ≠ 0 := by
  intro h
  apply hv
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [psi] at h1 h2
  ext k
  fin_cases k <;> simp [h1, h2]

noncomputable def loopFun (R : ℝ) (t : I) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![R * Real.cos (2 * Real.pi * t), R * Real.sin (2 * Real.pi * t)]

theorem loopFun_cont (R : ℝ) : Continuous (loopFun R) := by
  unfold loopFun
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun k => ?_
  fin_cases k
  · simp; fun_prop
  · simp; fun_prop

noncomputable def loop (R : ℝ) : Path (WithLp.toLp 2 ![R, 0] : EuclideanSpace ℝ (Fin 2))
    (WithLp.toLp 2 ![R, 0]) where
  toFun := loopFun R
  continuous_toFun := loopFun_cont R
  source' := by simp [loopFun]
  target' := by simp [loopFun]

theorem loop_norm (R : ℝ) (hR : 0 ≤ R) (t : I) : ‖loopFun R t‖ = R := by
  rw [EuclideanSpace.norm_eq]
  simp only [loopFun, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have : (R * Real.cos (2 * Real.pi * t)) ^ 2 + (R * Real.sin (2 * Real.pi * t)) ^ 2 = R ^ 2 := by
    have := Real.cos_sq_add_sin_sq (2 * Real.pi * (t : ℝ))
    nlinarith
  rw [this, Real.sqrt_sq hR]

theorem psi_loop (R : ℝ) (hR : 0 < R) (t : I) :
    psi (loopFun R t) = Complex.exp ((Real.log R : ℂ) + ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, Real.exp_log hR,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [psi, loopFun, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  push_cast
  ring

end OMA.W254

open unitInterval in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469886.main) := by
  intro h
  have hX : OMA.S_mo_469886.IsStrongDeformationRetract (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨⟨fun q => q.2, continuous_snd⟩, fun _ => rfl, fun _ => Set.mem_univ _, fun _ _ _ => rfl⟩
  obtain ⟨D, hD, hCD, -, hloop⟩ := h 2 Set.univ hX {0} isCompact_singleton (Set.subset_univ _)
  obtain ⟨R0, hR0⟩ := hD.isBounded.subset_closedBall 0
  set R : ℝ := |R0| + 1 with hRdef
  have hRpos : 0 < R := by positivity
  have hnotD : ∀ t, OMA.W254.loopFun R t ∉ D := by
    intro t ht
    have := hR0 ht
    rw [Metric.mem_closedBall, dist_zero_right, OMA.W254.loop_norm R hRpos.le] at this
    have := le_abs_self R0
    linarith
  obtain ⟨F, hF⟩ := hloop _ (OMA.W254.loop R) (fun t => ⟨Set.mem_univ _, hnotD t⟩)
  have hFne : ∀ q, F q ≠ 0 := fun q hq => (hF q).2 hq
  let p : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have cov : IsCoveringMap p := Complex.isCoveringMap_exp
  have hx0 : (WithLp.toLp 2 ![R, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    simp at this
    linarith
  have hlne : ∀ t, OMA.W254.loopFun R t ≠ 0 := fun t h0 => by
    have := OMA.W254.loop_norm R hRpos.le t
    rw [h0, norm_zero] at this
    linarith
  let g0 : C(I, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨OMA.W254.psi (OMA.W254.loopFun R t), OMA.W254.psi_ne (hlne t)⟩,
      (OMA.W254.psi_cont.comp (OMA.W254.loopFun_cont R)).subtype_mk _⟩
  let c : {z : ℂ // z ≠ 0} := ⟨OMA.W254.psi (WithLp.toLp 2 ![R, 0]), OMA.W254.psi_ne hx0⟩
  let H : ContinuousMap.HomotopyRel g0 (ContinuousMap.const I c) {0, 1} :=
    { toFun := fun q => ⟨OMA.W254.psi (F q), OMA.W254.psi_ne (hFne q)⟩
      continuous_toFun := (OMA.W254.psi_cont.comp F.continuous).subtype_mk _
      map_zero_left := fun t => by
        apply Subtype.ext
        simp only [ContinuousMap.coe_mk, g0]
        rw [F.apply_zero]
        rfl
      map_one_left := fun t => by
        apply Subtype.ext
        simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, c]
        rw [F.apply_one]
        rfl
      prop' := by
        intro s t ht
        apply Subtype.ext
        simp only [ContinuousMap.coe_mk, g0]
        rcases ht with rfl | ht
        · rw [Path.Homotopy.source]
          have := (OMA.W254.loop R).source
          exact congrArg OMA.W254.psi this.symm
        · rw [Set.mem_singleton_iff] at ht
          subst ht
          rw [Path.Homotopy.target]
          have := (OMA.W254.loop R).target
          exact congrArg OMA.W254.psi this.symm }
  let e : ℂ := (Real.log R : ℂ)
  have hce : c = p e := by
    apply Subtype.ext
    simp only [c, p, e]
    have := OMA.W254.psi_loop R hRpos 0
    simp only [Set.Icc.coe_zero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at this
    rw [← this]
    simp [OMA.W254.loopFun]
  have h0 : g0 0 = p e := by
    rw [← hce]
    apply Subtype.ext
    simp only [ContinuousMap.coe_mk, g0, c]
    simp [OMA.W254.loopFun]
  have h1 : (ContinuousMap.const I c) 0 = p e := hce
  have key := cov.liftPath_apply_one_eq_of_homotopicRel ⟨H⟩ e h0 h1
  let Γ : C(I, ℂ) := ⟨fun t => (Real.log R : ℂ) + ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I, by fun_prop⟩
  have hΓ : Γ = cov.liftPath g0 e h0 := by
    rw [cov.eq_liftPath_iff']
    refine ⟨?_, ?_⟩
    · funext t
      apply Subtype.ext
      simp only [Function.comp_apply, p, Γ, g0, ContinuousMap.coe_mk]
      rw [OMA.W254.psi_loop R hRpos t]
    · simp [Γ, e]
  rw [← hΓ, cov.liftPath_const hce] at key
  simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, Γ, e, Set.Icc.coe_one, mul_one] at key
  push_cast at key
  have : (2 * Real.pi : ℂ) * Complex.I = 0 := by linear_combination key
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at this
