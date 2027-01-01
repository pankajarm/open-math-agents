import OMAStatements.S_mo_364843_c2
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Homeomorph.Defs

open Module

theorem OMA.solution : type_of% @OMA.S_mo_364843_c2.main := by
  intro R A B k C _ _ _ _ _ _ _ _ _ _ _ _ _ _ I J _ _ _ _ _ _ a b h
  obtain ⟨s⟩ := h
  have eq := s.toLinearEquiv.finrank_eq
  rw [finrank_baseChange, finrank_baseChange] at eq
  refine ⟨eq, ?_⟩
  have ha := a.toLinearEquiv.finrank_eq
  have hb := b.toLinearEquiv.finrank_eq
  rw [finrank_baseChange, finrank_pi] at ha hb
  let σ := Fintype.equivOfCardEq (ha.symm.trans (eq.trans hb))
  let e : I ≃ₜ J := ⟨σ, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  let P := AlgEquiv.piCongrLeft' C (fun _ : I => C) σ
  refine ⟨e, (a.trans P).trans b.symm, ?_⟩
  intro x i
  change b (b.symm (P (a x))) (σ i) = a x i
  rw [b.apply_symm_apply]
  change a x (σ.symm (σ i)) = a x i
  rw [σ.symm_apply_apply]
