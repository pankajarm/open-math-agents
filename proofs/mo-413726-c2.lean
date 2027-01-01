import OMAStatements.S_mo_413726_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_413726_c2

theorem OMA.solution : type_of% @OMA.S_mo_413726_c2.main := by
  intro A B X a m b n D g R T r S C hr _hs hc tr bound h
  have rp : 0 < r := by linarith
  have pull (x y : A) : h (D x) (D y) = r*g x y := by
    simp [h, extendMetric]
  constructor
  · intro x y pos
    have ar : area h (D x) (D y) = r^2 * area g x y := by
      simp only [area, pull]
      ring
    have scale : r * K h T (D x) (D y) = K g R x y := by
      unfold K
      rw [tr, pull, ar]
      have hn : area g x y ≠ 0 := pos.ne'
      field_simp
    refine ⟨scale, ?_⟩
    apply le_of_mul_le_mul_left _ rp
    rw [scale]
    exact (bound _ _ pos).trans (by nlinarith)
  · intro E F L inj exp localInj u v hu hv he
    have hu' : g (D.symm u) (D.symm u) < S := lt_of_mul_lt_mul_left hu rp.le
    have hv' : g (D.symm v) (D.symm v) < S := lt_of_mul_lt_mul_left hv rp.le
    apply D.symm.injective
    apply localInj _ _ hu' hv'
    apply inj
    rw [← exp _ hu', ← exp _ hv']
    simpa using he
