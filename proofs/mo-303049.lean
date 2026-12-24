import OMAStatements.S_mo_303049
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_303049.main := by
  intro K _ I V W _ _ _ _
  constructor
  · intro f
    refine ⟨(f 1).support, fun x i hi => ?_⟩
    have : f x = x • f 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [this, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hi, smul_zero]
  · intro g hg
    obtain ⟨v, hv⟩ : ∃ v, g v ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (LinearMap.ext h)
    refine ⟨LinearMap.toSpanSingleton K V v, fun h => hv ?_⟩
    have := LinearMap.congr_fun h 1
    simpa using this
