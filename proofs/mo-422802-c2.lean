import OMAStatements.S_mo_422802_c2
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_422802_c2.main := by
  intro E _ _ _ _ μ _ hm
  constructor
  · intro δ hd hp
    obtain ⟨j,hj⟩ : ∃ j : E, δ j ≠ 0 := by
      by_contra! h
      exact hd (ContinuousLinearMap.ext h)
    let T := fun A : E →L[ℝ] ℝ => A + δ
    let f := fun A : E →L[ℝ] ℝ => A j / δ j
    have hf : Measurable f := (hm j).div_const _
    have step (A) : f (T A) = f A + 1 := by
      change (A j + δ j) / δ j = _ + _
      rw [add_div, div_self hj]
    have orbit (A) (n : ℕ) : f (T^[n] A) = f A + n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', step, ih, Nat.cast_succ, add_assoc]
    let S := fun k : ℤ => f ⁻¹' Set.Ico (k : ℝ) (k + 1)
    have cover : (⋃ k, S k) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro A
      exact Set.mem_iUnion.mpr ⟨⌊f A⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
    rw [← Measure.measure_univ_eq_zero, ← cover]
    apply measure_iUnion_null
    intro k
    by_contra hk
    have hs : MeasurableSet (S k) := hf measurableSet_Ico
    obtain ⟨A, hA, m, hm0, hret⟩ := hp.conservative.exists_mem_iterate_mem' hs hk
    have lower : (k : ℝ) ≤ f A := hA.1
    have upper : f (T^[m] A) < (k : ℝ) + 1 := hret.2
    have one : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
    rw [orbit] at upper
    exact (not_lt_of_ge (add_le_add lower one)) upper
  · intro H j
    constructor
    · rintro ⟨L,hL⟩ δ hδ
      rw [← hL, show H.mkQ δ = 0 from (Submodule.Quotient.mk_eq_zero H).mpr hδ, map_zero]
    · intro h
      let ev : (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ := ⟨⟨fun A => A j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      exact ⟨H.liftQ ev (fun δ hδ => h δ hδ), fun _ => rfl⟩
