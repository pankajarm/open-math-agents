import OMAStatements.S_mo_341357_c2
import Mathlib

namespace P5_341357

open OMA.S_mo_341357_c2

theorem four_dvd {G : Type} [AddCommGroup G] (a b : G) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (h2a : a + a = 0) (h2b : b + b = 0) : 4 ∣ Nat.card G := by
  let f : ZMod 2 →+ G := ZMod.lift 2 ⟨(zmultiplesHom G) a, by simp [two_zsmul, h2a]⟩
  let g : ZMod 2 →+ G := ZMod.lift 2 ⟨(zmultiplesHom G) b, by simp [two_zsmul, h2b]⟩
  have f1 : f 1 = a := by
    have := ZMod.lift_coe 2 (⟨(zmultiplesHom G) a, by simp [two_zsmul, h2a]⟩ : {f : ℤ →+ G // f 2 = 0}) 1
    simpa using this
  have g1 : g 1 = b := by
    have := ZMod.lift_coe 2 (⟨(zmultiplesHom G) b, by simp [two_zsmul, h2b]⟩ : {f : ℤ →+ G // f 2 = 0}) 1
    simpa using this
  let φ : ZMod 2 × ZMod 2 →+ G := f.coprod g
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ h
    have hx : x = 0 ∨ x = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x
    have hy : y = 0 ∨ y = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) y
    have hne : a + b ≠ 0 := fun h => hab (by
      rw [eq_neg_of_add_eq_zero_left h, eq_comm]; exact eq_neg_of_add_eq_zero_left h2b)
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp_all [φ, AddMonoidHom.coprod_apply]
  have h := AddSubgroup.card_dvd_of_injective φ hφ
  simpa using h

theorem key (F : Type) [Field F] [Finite F] (i l : F) (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (h0 : l ≠ 0) (h1 : l ≠ 1) :
    (legendre l).IsElliptic ∧ coeffAt l % 4 = 2 := by
  classical
  have := Fintype.ofFinite F
  have hΔ : (legendre l).Δ = 16 * (l * (l - 1)) ^ 2 := by
    simp only [legendre, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hE : (legendre l).IsElliptic := by
    refine ⟨?_⟩
    rw [hΔ, isUnit_iff_ne_zero]
    have h16 : (16 : F) ≠ 0 := by
      have : (16 : F) = 2 ^ 4 := by norm_num
      rw [this]; exact pow_ne_zero _ h2
    exact mul_ne_zero h16 (pow_ne_zero _ (mul_ne_zero h0 (sub_ne_zero.2 h1)))
  refine ⟨hE, ?_⟩
  have n0 : (legendre l).toAffine.Nonsingular 0 0 := by
    refine (WeierstrassCurve.Affine.equation_iff_nonsingular).1 ?_
    rw [WeierstrassCurve.Affine.equation_iff]; simp [legendre]
  have n1 : (legendre l).toAffine.Nonsingular 1 0 := by
    refine (WeierstrassCurve.Affine.equation_iff_nonsingular).1 ?_
    rw [WeierstrassCurve.Affine.equation_iff]; simp [legendre]
  have h4 : 4 ∣ Nat.card (legendre l).toAffine.Point := by
    refine four_dvd (WeierstrassCurve.Affine.Point.some _ _ n0) (WeierstrassCurve.Affine.Point.some _ _ n1)
      (by simp) (by simp) (by simp) ?_ ?_
    · exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, legendre])
    · exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, legendre])
  have hq : Fintype.card F % 4 ≠ 3 :=
    FiniteField.isSquare_neg_one_iff.1 ⟨i, by rw [← hi, sq]⟩
  have hodd : Fintype.card F % 2 = 1 := by
    refine FiniteField.odd_card_of_char_ne_two fun h => h2 ?_
    have := ringChar.Nat.cast_ringChar (R := F)
    rw [h] at this; exact_mod_cast this
  unfold coeffAt
  rw [Nat.card_eq_fintype_card (α := F)]
  omega

theorem final : (∀ (F : Type) [Field F] [Finite F] (i l : F), i ^ 2 = -1 → (2 : F) ≠ 0 →
      l ≠ 0 → l ≠ 1 → (legendre l).IsElliptic ∧ coeffAt l % 4 = 2) ∧
    (∀ (K : Type) [Field K] [NumberField K] (i : NumberField.RingOfIntegers K), i ^ 2 = -1 →
      ∀ l : NumberField.RingOfIntegers K, ∀ P : Ideal (NumberField.RingOfIntegers K), ∀ _ : P.IsMaximal,
        2 * l * (l - 1) ∉ P →
        letI : Field (NumberField.RingOfIntegers K ⧸ P) := Ideal.Quotient.field P
        (legendre (Ideal.Quotient.mk P l)).IsElliptic ∧
        (Ideal.absNorm P : ℤ) + 1 - Nat.card (legendre (Ideal.Quotient.mk P l)).toAffine.Point ≠ 0 ∧
        ((Ideal.absNorm P : ℤ) + 1 - Nat.card (legendre (Ideal.Quotient.mk P l)).toAffine.Point) % 4 = 2) := by
  refine ⟨fun F _ _ i l => key F i l, ?_⟩
  intro K _ _ i hi l P hP hl
  letI : Field (NumberField.RingOfIntegers K ⧸ P) := Ideal.Quotient.field P
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP (NumberField.RingOfIntegers.not_isField K)
  have : Finite (NumberField.RingOfIntegers K ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  have hne : Ideal.Quotient.mk P (2 * l * (l - 1)) ≠ 0 := fun h => hl (Ideal.Quotient.eq_zero_iff_mem.1 h)
  rw [map_mul, map_mul, map_sub, map_one, map_ofNat] at hne
  have a1 := left_ne_zero_of_mul hne
  have k := key _ (Ideal.Quotient.mk P i) (Ideal.Quotient.mk P l) (by rw [← map_pow, hi]; simp)
    (left_ne_zero_of_mul a1) (right_ne_zero_of_mul a1) (sub_ne_zero.1 (right_ne_zero_of_mul hne))
  have e : (Ideal.absNorm P : ℤ) = (Nat.card (NumberField.RingOfIntegers K ⧸ P) : ℤ) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨k.1, ?_, ?_⟩
  · rw [e]; intro h; have := k.2; unfold coeffAt at this; omega
  · rw [e]; exact k.2

end P5_341357

theorem OMA.solution : type_of% @OMA.S_mo_341357_c2.main := P5_341357.final
