import OMAStatements.S_mo_143606_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.LocallyConstant.Basic

open OMA.S_mo_143606_c2 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_143606_c2.main := by
  classical
  constructor
  · intro a b
    constructor
    · rintro ⟨x, y, hx, hy, hxy, dx, dy⟩
      apply tendsto_nhds_unique_of_eventuallyEq
        (dx.tendsto_slope_zero.mul dy.tendsto_slope_zero) tendsto_const_nhds
      exact Eventually.of_forall fun t => by
        simp only [zero_add, hx, hy, sub_zero, smul_eq_mul]
        rw [mul_mul_mul_comm, hxy, mul_zero]
    · intro hab
      refine ⟨fun t => a * t, fun t => b * t, mul_zero _, mul_zero _, ?_, ?_, ?_⟩
      · intro t
        rw [mul_mul_mul_comm, hab, zero_mul]
      · simpa using (hasDerivAt_id' (0 : ℂ)).const_mul a
      · simpa using (hasDerivAt_id' (0 : ℂ)).const_mul b
  · intro B _ _ act
    let x (w : OpenPart × B) := w.1.val.val.1
    let y (w : OpenPart × B) := w.1.val.val.2
    have cx : Continuous x := by unfold x; fun_prop
    have cy : Continuous y := by unfold y; fun_prop
    let f (w : OpenPart × B) : ℚ := if x w = 0 then 0 else 1
    refine ⟨f, ?_, ?_, ?_⟩
    · apply (IsLocallyConstant.iff_eventually_eq f).mpr
      intro w
      rcases w.1.property with hx | hy
      · have h : x w ≠ 0 := hx
        filter_upwards [cx.continuousAt.eventually_ne h] with v hv
        simp [f, h, hv]
      · have h : y w ≠ 0 := hy
        have hz (v) (hv : y v ≠ 0) : x v = 0 :=
          (mul_eq_zero.mp v.1.val.property).resolve_right hv
        filter_upwards [cy.continuousAt.eventually_ne h] with v hv
        simp [f, hz v hv, hz w h]
    · intro t z b
      simp [f, x, dilate, t.ne_zero]
    · rintro ⟨F, hc, he⟩
      let b : B := Classical.arbitrary B
      let u : OpenPart := ⟨⟨(1, 0), mul_zero _⟩, Or.inl one_ne_zero⟩
      let v : OpenPart := ⟨⟨(0, 1), zero_mul _⟩, Or.inr one_ne_zero⟩
      let L : ℂ → Node × B := fun t => (⟨(t, 0), mul_zero _⟩, b)
      let R : ℂ → Node × B := fun t => (⟨(0, t), zero_mul _⟩, b)
      have hl := (hc.comp_continuous (show Continuous L by unfold L; fun_prop)).apply_eq_of_preconnectedSpace 1 0
      have hr := (hc.comp_continuous (show Continuous R by unfold R; fun_prop)).apply_eq_of_preconnectedSpace 0 1
      have eq : F (u.val, b) = F (v.val, b) := hl.trans hr
      rw [he, he] at eq
      simp [u, v, f, x] at eq
