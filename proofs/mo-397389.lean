import OMAStatements.S_mo_397389

open scoped BigOperators

namespace OMA.P_mo_397389

private def sumMap (m : ℕ) : (Fin (m + 1) → ℤ) →ₗ[ℤ] ℤ where
  toFun f := ∑ i : Fin (m + 1), f i
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.mul_sum]

private lemma sumMap_single (m : ℕ) (j : Fin (m + 1)) :
    sumMap m (Pi.single j (1 : ℤ)) = 1 := by
  change ∑ i : Fin (m + 1), Pi.single j (1 : ℤ) i = 1
  simp [Pi.single_apply]

private lemma sumMap_topDifferential (m : ℕ) (a : OMA.S_mo_397389.OmittedPair m → ℤ) :
    sumMap m (OMA.S_mo_397389.topDifferential m a) = 0 := by
  unfold OMA.S_mo_397389.topDifferential
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, map_sub, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro p _
  rw [sumMap_single, sumMap_single, sub_self, mul_zero]

end OMA.P_mo_397389

theorem OMA.solution : type_of% @OMA.S_mo_397389.main := by
  intro m
  refine ⟨⟨Submodule.Quotient.mk (Pi.single (0 : Fin (m + 1)) (1 : ℤ)), 0, ?_⟩⟩
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  rcases h with ⟨a, ha⟩
  have h0 := OMA.P_mo_397389.sumMap_topDifferential m a
  rw [ha] at h0
  have h1 : OMA.P_mo_397389.sumMap m (Pi.single (0 : Fin (m + 1)) (1 : ℤ)) = 1 := by
    change ∑ i : Fin (m + 1), Pi.single (0 : Fin (m + 1)) (1 : ℤ) i = 1
    simp [Pi.single_apply]
  omega
