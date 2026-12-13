import OMAStatements.S_mo_487551
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_487551.tp_apply (K L : Type) [Field K] [Field L] [Algebra K L] (x : L) :
    OMA.S_mo_487551.traceProj K L x
      = algebraMap K L ((Module.finrank K L : K)⁻¹ * Algebra.trace K L x) := by
  simp [OMA.S_mo_487551.traceProj, smul_eq_mul]

theorem OMA.S_mo_487551.tp_alg (K L : Type) [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] (hd : (Module.finrank K L : K) ≠ 0) (c : K) :
    OMA.S_mo_487551.traceProj K L (algebraMap K L c) = algebraMap K L c := by
  rw [OMA.S_mo_487551.tp_apply, Algebra.trace_algebraMap, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hd, one_mul]

theorem OMA.S_mo_487551.aux (K L : Type) [Field K] [Field L] [Algebra K L] [Module.Finite K L] :
      (Module.finrank K L : K) ≠ 0 →
      (OMA.S_mo_487551.traceProj K L).comp (OMA.S_mo_487551.traceProj K L)
        = OMA.S_mo_487551.traceProj K L ∧
      LinearMap.range (OMA.S_mo_487551.traceProj K L) = LinearMap.range (Algebra.linearMap K L) ∧
      LinearMap.ker (OMA.S_mo_487551.traceProj K L) = LinearMap.ker (Algebra.trace K L) ∧
      IsCompl (LinearMap.range (Algebra.linearMap K L)) (LinearMap.ker (Algebra.trace K L)) := by
  intro hd
  have hP := OMA.S_mo_487551.tp_apply K L
  have hA := OMA.S_mo_487551.tp_alg K L hd
  have hker : LinearMap.ker (OMA.S_mo_487551.traceProj K L) = LinearMap.ker (Algebra.trace K L) := by
    ext x
    simp only [LinearMap.mem_ker, hP]
    constructor
    · intro h
      have h2 := (FaithfulSMul.algebraMap_injective K L) (h.trans (map_zero _).symm)
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 (inv_ne_zero hd)
      · exact h3
    · intro h; simp [h]
  have hrange : LinearMap.range (OMA.S_mo_487551.traceProj K L)
      = LinearMap.range (Algebra.linearMap K L) := by
    ext x
    simp only [LinearMap.mem_range, Algebra.linearMap_apply]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨_, (hP y).symm⟩
    · rintro ⟨c, rfl⟩; exact ⟨algebraMap K L c, hA c⟩
  refine ⟨?_, hrange, hker, ?_⟩
  · ext x
    simp only [LinearMap.comp_apply]
    rw [hP x, hA]
  · constructor
    · rw [Submodule.disjoint_def]
      rintro x ⟨c, rfl⟩ hx
      rw [← hker, LinearMap.mem_ker] at hx
      simp only [Algebra.linearMap_apply] at hx ⊢
      rw [← hA c]; exact hx
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have : x = OMA.S_mo_487551.traceProj K L x + (x - OMA.S_mo_487551.traceProj K L x) := by
        ring
      rw [this]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [← hrange]; exact ⟨x, rfl⟩
      · rw [← hker, LinearMap.mem_ker, map_sub, hP x, hA, sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_487551.main := by
  intro K L _ _ _ _ hd
  exact OMA.S_mo_487551.aux K L hd
