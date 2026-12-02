import OMAStatements.S_mo_282560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282560.main := by
  intro A _ _ _
  constructor
  · rintro ⟨x, y, hxy⟩ C hC hpos
    apply hxy
    have hcomm : ∀ a b : A, 0 ≤ a → 0 ≤ b → a * b = b * a := by
      intro a b ha hb
      have h := hpos _ (hC a b ha hb)
      rw [LinearMap.mul'_apply] at h
      have hs := h.isSelfAdjoint
      rw [IsSelfAdjoint, star_mul, ha.isSelfAdjoint.star_eq, hb.isSelfAdjoint.star_eq] at hs
      exact hs.symm
    have hmem : ∀ z : A, z ∈ Submodule.span ℂ {a : A | 0 ≤ a} := by
      intro z; rw [CStarAlgebra.span_nonneg]; trivial
    have step1 : ∀ b : A, 0 ≤ b → ∀ z : A, z * b = b * z := by
      intro b hb z
      induction hmem z using Submodule.span_induction with
      | mem w hw => exact hcomm w b hw hb
      | zero => simp
      | add u v _ _ hu hv => rw [add_mul, mul_add, hu, hv]
      | smul c u _ hu => rw [smul_mul_assoc, mul_smul_comm, hu]
    have step2 : ∀ z w : A, z * w = w * z := by
      intro z w
      induction hmem w using Submodule.span_induction with
      | mem v hv => exact step1 v hv z
      | zero => simp
      | add u v _ _ hu hv => rw [add_mul, mul_add, hu, hv]
      | smul c u _ hu => rw [smul_mul_assoc, mul_smul_comm, hu]
    exact step2 x y
  · intro hcomm t ht
    induction ht using AddSubmonoid.closure_induction with
    | mem t ht =>
      obtain ⟨a, b, ha, hb, rfl⟩ := ht
      rw [LinearMap.mul'_apply]
      exact Commute.mul_nonneg ha hb (hcomm a b)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy

