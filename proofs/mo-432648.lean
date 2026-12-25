import OMAStatements.S_mo_432648
import Mathlib

namespace OMA_H_S

lemma gl (p : ℕ) [Fact p.Prime] : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_two, ZMod.card]

lemma sl (p : ℕ) [Fact p.Prime] : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) := by
  have hp : p.Prime := Fact.out
  let f : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) →* (ZMod p)ˣ := Matrix.GeneralLinearGroup.det
  have hf : Function.Surjective f := by
    intro u
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![(u : ZMod p), 0; 0, 1] (by simp [Matrix.det_fin_two]), ?_⟩
    ext
    simp [f, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]
  have e : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) ≃ f.ker :=
    { toFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, by
        rw [MonoidHom.mem_ker]; ext; simp [f]⟩
      invFun := fun A => ⟨(A.1 : Matrix (Fin 2) (Fin 2) (ZMod p)), by
        have := congrArg Units.val (MonoidHom.mem_ker.mp A.2)
        simpa [f] using this⟩
      left_inv := fun A => by ext; simp
      right_inv := fun A => by
        apply Subtype.ext
        apply Units.ext
        ext i j
        rfl }
  have h := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top, gl p,
    Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units, ← Nat.card_congr e] at h
  have h1 : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.eq_of_mul_eq_mul_right h1
  rw [h]
  have : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub_one, sq]
  rw [this]
  ring

lemma pw {R : Type*} [Ring R] (N : R) (h : N ^ 2 = 0) (k : ℕ) : (1 + N) ^ k = 1 + (k : R) * N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, mul_assoc, ← sq, h, mul_zero, add_zero]
    push_cast
    rw [add_mul, one_mul]
    abel

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_432648.main := by
  refine ⟨fun p _ => OMA_H_S.gl p, fun p _ => OMA_H_S.sl p, ?_, ?_⟩
  · intro p _ N hN
    have key : ∀ k : ℕ, (1 + N) ^ k = 1 + (k : ZMod p) • N := by
      intro k
      rw [OMA_H_S.pw N hN, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    refine ⟨by rw [key]; simp, fun hne k hk hkp hc => ?_⟩
    rw [key, add_eq_left, smul_eq_zero] at hc
    rcases hc with hc | hc
    · rw [ZMod.natCast_eq_zero_iff] at hc
      exact absurd (Nat.le_of_dvd hk hc) (by omega)
    · exact hne hc
  · intro p _
    refine ⟨by rw [Nat.card_eq_fintype_card, ZMod.card_units], fun u => ZMod.units_pow_card_sub_one_eq_one p u⟩
