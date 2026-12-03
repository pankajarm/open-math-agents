import OMAStatements.S_oeis_a144686
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a144686.main) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  obtain ⟨-, D, hD, -⟩ := hN (N + 3) (by omega)
  obtain ⟨⟨π, hπ⟩, hac, -, -⟩ := hD
  let i0 : Fin (N + 3) := ⟨0, by omega⟩
  let i1 : Fin (N + 3) := ⟨1, by omega⟩
  let i2 : Fin (N + 3) := ⟨2, by omega⟩
  have h01 : i0 < i1 := by simp [i0, i1, Fin.lt_def]
  have h12 : i1 < i2 := by simp [i1, i2, Fin.lt_def]
  have e0 : π⁻¹ (π i0) = i0 := by simp
  have e1 : π⁻¹ (π i1) = i1 := by simp
  have e2 : π⁻¹ (π i2) = i2 := by simp
  apply hac (π i0) (π i1) (π i2) (by simp [π.injective.eq_iff, i0, i1])
    (by simp [π.injective.eq_iff, i1, i2]) (by simp [π.injective.eq_iff, i0, i2])
  refine ⟨π, hπ, π, hπ, π, hπ, ?_, ?_, ?_⟩ <;>
    simp only [OMA.S_oeis_a144686.IsCyclic, e0, e1, e2] <;> simp [h01, h12]
