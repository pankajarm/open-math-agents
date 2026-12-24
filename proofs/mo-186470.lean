import OMAStatements.S_mo_186470
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_186470.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P J _ _ i n e h σ τ
    have hs : ∀ y, σ (σ y) = e • σ y := by
      intro y
      change i (n (i (n y))) = e • i (n y)
      rw [h, map_zsmul]
    have ht : ∀ y, τ y = e • y - σ y := fun y => rfl
    have hst : ∀ y, σ (τ y) = 0 := by
      intro y
      rw [ht, map_sub, map_zsmul, hs, sub_self]
    have hts : ∀ y, τ (σ y) = 0 := by
      intro y
      rw [ht, hs, sub_self]
    refine ⟨hs, ?_, ?_, ?_, hst, hts, ?_⟩
    · intro y
      change n (i (n y)) = e • n y
      rw [h]
    · intro x
      change i (n (i x)) = e • i x
      rw [h, map_zsmul]
    · intro y
      conv_lhs => rw [ht (τ y), hst, sub_zero]
    · intro y
      rw [ht]
      abel
  · intro J _ τ h sm sp
    have hm : ∀ y, sm y = y - τ y := fun y => rfl
    have hp : ∀ y, sp y = y + τ y := fun y => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      simp only [hm, map_sub, h, two_zsmul]
      abel
    · intro y
      simp only [hp, map_add, h, two_zsmul]
      abel
    · intro y
      simp only [hm, hp, map_add, h]
      abel
    · intro y
      simp only [hm, hp, map_sub, h]
      abel
    · intro y
      simp only [hm, hp, two_zsmul]
      abel
    · intro y
      rw [hm, sub_eq_zero, eq_comm]
  · intro p e
    refine ⟨?_, one_pow p, rfl⟩
    have : (p.factorial : ℚ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
    rw [mul_div_assoc, div_self this, mul_one]
  · intro C J P _ _ aj n α
    have ha : ∀ p q, α p q = n (aj q) - n (aj p) := fun p q => map_sub n _ _
    refine ⟨?_, ?_, ?_⟩
    · intro p
      rw [ha, sub_self]
    · intro a b c
      simp only [ha]
      abel
    · intro ι S m q a b hm
      simp only [ha, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hm, zero_smul]
