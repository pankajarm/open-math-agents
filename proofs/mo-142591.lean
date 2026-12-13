import OMAStatements.S_mo_142591
import Mathlib
-- Credit: @pankajarm

theorem OMA.x217w3_all142591 (k B G : Type) [Field k] [CommRing B] [Algebra k B]
    [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G k B]
    (hc : (Fintype.card G : k) ≠ 0) :
    ∃ R : B →ₗ[k] B,
        (∀ b : B, R b = (Fintype.card G : k)⁻¹ • ∑ g : G, g • b) ∧
        (∀ b : B, ∀ g : G, g • R b = R b) ∧
        (∀ a : B, (∀ g : G, g • a = a) → R a = a) ∧
        (∀ b : B, R (R b) = R b) ∧
        (∀ a b : B, (∀ g : G, g • a = a) → R (a * b) = a * R b) := by
  set c : k := (Fintype.card G : k)
  let R : B →ₗ[k] B := c⁻¹ • ∑ g : G, DistribMulAction.toLinearMap k B g
  have hR : ∀ b : B, R b = c⁻¹ • ∑ g : G, g • b := by
    intro b
    simp only [R, LinearMap.smul_apply, LinearMap.sum_apply]
    rfl
  have h2 : ∀ b : B, ∀ g : G, g • R b = R b := by
    intro b g
    rw [hR, smul_comm, Finset.smul_sum]
    congr 1
    simp_rw [smul_smul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) (fun h => (g * h) • b) (fun h => h • b)
      (fun _ => rfl)
  have h3 : ∀ a : B, (∀ g : G, g • a = a) → R a = a := by
    intro a ha
    rw [hR]
    simp_rw [ha]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  refine ⟨R, hR, h2, h3, fun b => h3 _ (h2 b), ?_⟩
  intro a b ha
  rw [hR, hR]
  simp_rw [smul_mul', ha]
  rw [← Finset.mul_sum, mul_smul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_142591.main :=
  fun k B G _ _ _ _ _ _ _ hc => OMA.x217w3_all142591 k B G hc
