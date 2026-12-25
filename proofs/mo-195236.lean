import OMAStatements.S_mo_195236
import Mathlib

namespace OMA_H_S

theorem key {G : Type} [Group G] {g h : G} (c : Commute g h) (a b d e x y : ℤ) :
    (g ^ a * h ^ b) ^ x * (g ^ d * h ^ e) ^ y = g ^ (a * x + d * y) * h ^ (b * x + e * y) := by
  have c' : ∀ m n : ℤ, Commute (g ^ m) (h ^ n) := fun m n => (c.zpow_left m).zpow_right n
  rw [(c' a b).mul_zpow, (c' d e).mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    zpow_add, zpow_add, mul_assoc, ← mul_assoc (h ^ (b * x)), ← (c' (d*y) (b*x)).eq]
  simp only [mul_assoc]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_195236.main := by
  intro G _ CommPair rightAct leftAct
  have h1 : ∀ p : CommPair, rightAct 1 p = p := by
    intro p
    apply Subtype.ext
    apply Prod.ext <;> simp [rightAct]
  have h2 : ∀ (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p : CommPair),
      rightAct (M * N) p = rightAct N (rightAct M p) := by
    intro M N p
    apply Subtype.ext
    apply Prod.ext
    · simp only [rightAct]
      rw [OMA_H_S.key p.2]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [rightAct]
      rw [OMA_H_S.key p.2]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have l1 : ∀ p : CommPair, leftAct 1 p = p := by
    intro p
    show rightAct 1⁻¹ p = p
    rw [inv_one]
    exact h1 p
  have l2 : ∀ (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p : CommPair),
      leftAct (M * N) p = leftAct M (leftAct N p) := by
    intro M N p
    show rightAct (M * N)⁻¹ p = rightAct M⁻¹ (rightAct N⁻¹ p)
    rw [mul_inv_rev]
    exact h2 _ _ p
  refine ⟨h1, h2, l1, l2, ?_⟩
  intro X actX j hj isCocycle Form
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k ε hε M N p x
    rw [hε M N p, hj M N x, mul_zpow]
    exact mul_mul_mul_comm _ _ _ _
  · intro k ε
    refine ⟨?_, ?_, ?_⟩
    · intro M p x
      simp
    · intro f hf g hg M p x
      simp only [Pi.add_apply]
      rw [hf M p x, hg M p x, mul_add]
    · intro c f hf M p x
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hf M p x]
      ring
  · intro k1 k2 ε1 ε2 f1 f2 hf1 hf2 M p x
    simp only
    rw [hf1 M p x, hf2 M p x, zpow_add]
    push_cast
    ring
  · intro k ε u ε'
    refine ⟨fun f q => (u q.1 : ℂ) * f q, fun g q => ((u q.1)⁻¹ : ℂˣ) * g q, ?_, ?_, ?_, ?_⟩
    · intro f
      funext q
      simp
    · intro f
      funext q
      simp
    · intro f hf M p x
      simp only [ε']
      rw [hf M p x]
      push_cast
      have := (u p).ne_zero
      field_simp
    · intro g hg M p x
      simp only
      rw [hg M p x]
      simp only [ε']
      push_cast
      have := (u p).ne_zero
      have := (u (leftAct M p)).ne_zero
      field_simp
