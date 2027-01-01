import OMAStatements.S_mo_323231_c2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

theorem OMA.solution : type_of% @OMA.S_mo_323231_c2.main := by
  intro K ι H X W D _ _ _ _ _ _ _ _ _ _ _ i p j r w t s F q
    _iInj pSur iEx jInj _rSur jEx wInj tSur wEx si rs Fj tF N
  have sInj : Function.Injective s := by
    refine (injective_iff_map_eq_zero s).mpr ?_
    intro x hx
    have mem : x ∈ p.ker := by
      rw [LinearMap.mem_ker, ← rs, hx, map_zero]
    obtain ⟨a, rfl⟩ := iEx.symm ▸ mem
    have ha : a = 0 := jInj (by rw [← si, hx, map_zero])
    rw [ha, map_zero]
  have sSur : Function.Surjective s := by
    intro y
    obtain ⟨x, hx⟩ := pSur (r y)
    have mem : y - s x ∈ r.ker := by
      rw [LinearMap.mem_ker, map_sub, rs, hx, sub_self]
    rw [← jEx] at mem
    obtain ⟨a,ha⟩ := mem
    exact ⟨i a + x, by rw [map_add, si, ha, sub_add_cancel]⟩
  have wsInj : Function.Injective (w.comp s) := wInj.comp sInj
  have wsEx : (w.comp s).range = t.ker := by
    rw [← wEx]
    ext d
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨s x, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := sSur y
      exact ⟨x, rfl⟩
  have nKer : N.ker = t.ker := by
    ext d
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change w (j (t d)) = 0 ↔ t d = 0
    constructor
    · intro h
      exact jInj (wInj (by rw [h, map_zero, map_zero]))
    · intro h
      rw [h, map_zero, map_zero]
  have dim := t.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr tSur, finrank_top,
    Module.finrank_fintype_fun_eq_card, ← wsEx, LinearMap.finrank_range_of_inj wsInj] at dim
  refine ⟨wsInj, wsEx.trans nKer.symm, ?_, ?_, by omega, ?_⟩
  · intro d
    have h : N d ∈ t.ker := wEx ▸ (show N d ∈ w.range from ⟨j (t d), rfl⟩)
    exact LinearMap.mem_ker.mp (nKer.symm ▸ h)
  · intro d
    change w (j (t (F d))) = q • F (w (j (t d)))
    rw [tF, map_smul, map_smul, Fj]
  · rintro h ⟨e⟩
    have := Fintype.card_pos (α := ι)
    have := e.finrank_eq
    omega
