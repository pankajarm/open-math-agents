import OMAStatements.S_mo_287656_c2
import Mathlib.Init

open OMA.S_mo_287656_c2

theorem OMA.solution : type_of% @OMA.S_mo_287656_c2.main := by
  intro A R separation N p hN g unique
  let d : Formula 1 := .neg (.someVar (.both g (.mem 1 0)))
  have meaning (y : A) : unary R d y ↔ ¬ ∃ z, binary R g z y ∧ R y z := by
    rfl
  obtain ⟨D, hD⟩ := separation p d
  refine ⟨D, ?_, ?_⟩
  · intro x hx
    exact (hN x).mpr ((hD x).mp hx).1
  intro y hy code
  have outside : ¬ R y D := by
    intro inside
    have neg := (meaning y).mp ((hD y).mp inside).2.1
    exact neg ⟨D, code, inside⟩
  apply outside
  apply (hD y).mpr
  refine ⟨(hN y).mp hy, (meaning y).mpr ?_, N, hN⟩
  rintro ⟨z, hz, hmem⟩
  have eq := unique z D y hz code
  rw [eq] at hmem
  exact outside hmem
