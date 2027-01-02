import OMAStatements.S_mo_300242_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_300242_c2

theorem OMA.solution : type_of% @OMA.S_mo_300242_c2.main := by
  intro G A B _ _ _ _ p π σ τ u surj torsion ker action compat inv unit
  constructor
  · intro y hy
    obtain ⟨z, hz⟩ := surj y
    refine ⟨u * (∑ h : G, σ h z), ?_, ?_⟩
    · intro g
      rw [map_mul, inv g, map_sum]
      apply congrArg (fun b : B => u*b)
      let e : G ≃ G :=
        ⟨fun h => g*h, fun h => g⁻¹*h, fun h => inv_mul_cancel_left g h,
          fun h => mul_inv_cancel_left g h⟩
      apply Fintype.sum_equiv e
      exact fun h => action g h z
    · have one : π u * (Fintype.card G : A) = 1 := by
        have h := congrArg π unit
        rwa [map_mul, map_natCast, map_one] at h
      have back (h : G) : π (σ h z) = y := by rw [compat, hz, hy h]
      rw [map_mul, map_sum]
      simp only [back, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← mul_assoc, one, one_mul]
  · intro x hx
    constructor
    · intro z
      obtain ⟨y, h⟩ := (ker x).1 z
      refine ⟨y, ?_, h⟩
      intro g
      apply torsion
      change (p:B) * σ g y = (p:B)*y
      calc
        _ = σ g ((p:B)*y) := by rw [map_mul, map_natCast]
        _ = (p:B)*y := by rw [← h, hx g]
    · rintro ⟨y, _, h⟩
      exact (ker x).2 ⟨y, h⟩
