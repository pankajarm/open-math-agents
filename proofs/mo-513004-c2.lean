import OMAStatements.S_mo_513004_c2
import Mathlib

namespace P1SS
open OMA.S_mo_513004_c2

section
variable {p : ℕ} [Fact p.Prime]

theorem card_points (hp : 5 ≤ p) (a b : ℤ) (hD : (curve p a b).Δ ≠ 0)
    (h0 : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b) = 0) :
    Nat.card (curve p a b).toAffine.Point = p + 1 := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  let T : Type := Σ x : ZMod p, {y : ZMod p // y ^ 2 = x ^ 3 + a * x + b}
  have hns : ∀ x y : ZMod p, (curve p a b).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
    intro x y
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hD,
      WeierstrassCurve.Affine.equation_iff]
    simp [curve]
  let e : (curve p a b).toAffine.Point ≃ Option T :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨x, y, (hns x y).mp h⟩
      invFun := fun o => match o with
        | none => .zero
        | some ⟨x, y, h⟩ => .some x y ((hns x y).mpr h)
      left_inv := by rintro (_ | ⟨x, y, h⟩) <;> rfl
      right_inv := by rintro (_ | ⟨x, y, h⟩) <;> rfl }
  have hT : (Fintype.card T : ℤ) = p := by
    rw [Fintype.card_sigma]
    push_cast
    have : ∀ x : ZMod p, (Fintype.card {y : ZMod p // y ^ 2 = x ^ 3 + a * x + b} : ℤ) =
        quadraticChar (ZMod p) (x ^ 3 + a * x + b) + 1 := by
      intro x
      rw [← quadraticChar_card_sqrts hF, Set.toFinset_card]
      rfl
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_add_distrib, h0]
    simp [ZMod.card]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option]
  have : Fintype.card T = p := by exact_mod_cast hT
  rw [this]

theorem small_ne (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 := by
  constructor
  · intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).mp this)) (by omega)
  · intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).mp this)) (by omega)

theorem ss_a (hp : 5 ≤ p) (h4 : p % 4 = 3) (a : ℤ) (ha : (a : ZMod p) ≠ 0) :
    IsSupersingularAt p a 0 := by
  obtain ⟨h2, h3⟩ := small_ne hp
  have hD : (curve p a 0).Δ ≠ 0 := by
    have : (curve p a 0).Δ = -(2 ^ 6 * (a : ZMod p) ^ 3) := by
      simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      ring
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ ha))
  refine ⟨hD, card_points hp a 0 hD ?_⟩
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, ZMod.exists_sq_eq_neg_one_iff]
    simp [h4]
  have h := Equiv.sum_comp (Equiv.neg (ZMod p))
    (fun x => quadraticChar (ZMod p) (x ^ 3 + a * x + (0 : ℤ)))
  have h' : ∀ x : ZMod p, quadraticChar (ZMod p) ((Equiv.neg (ZMod p) x) ^ 3 + a * (Equiv.neg (ZMod p) x) + (0 : ℤ))
      = - quadraticChar (ZMod p) (x ^ 3 + a * x + (0 : ℤ)) := by
    intro x
    have : (Equiv.neg (ZMod p) x) ^ 3 + a * (Equiv.neg (ZMod p) x) + ((0 : ℤ) : ZMod p)
        = (-1) * (x ^ 3 + a * x + ((0 : ℤ) : ZMod p)) := by
      simp only [Equiv.neg_apply, Int.cast_zero]; ring
    rw [this, map_mul, hneg, neg_one_mul]
  rw [Finset.sum_congr rfl fun x _ => h' x, Finset.sum_neg_distrib] at h
  linarith

theorem ss_b (hp : 5 ≤ p) (h3' : p % 3 = 2) (b : ℤ) (hb : (b : ZMod p) ≠ 0) :
    IsSupersingularAt p 0 b := by
  obtain ⟨h2, h3⟩ := small_ne hp
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hD : (curve p 0 b).Δ ≠ 0 := by
    have : (curve p 0 b).Δ = -(2 ^ 4 * 3 ^ 3 * (b : ZMod p) ^ 2) := by
      simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      ring
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) (pow_ne_zero _ hb))
  refine ⟨hD, card_points hp 0 b hD ?_⟩
  have hinj : Function.Injective (fun x : ZMod p => x ^ 3) := by
    obtain ⟨m, hm⟩ : ∃ m, 3 * m = p + (p - 1) := ⟨(2 * p - 1) / 3, by omega⟩
    have key : ∀ x : ZMod p, (x ^ 3) ^ m = x := by
      intro x
      rw [← pow_mul, hm, pow_add, ZMod.pow_card, ← pow_succ', Nat.sub_add_cancel (by omega), ZMod.pow_card]
    intro x y hxy
    rw [← key x, ← key y]
    exact congrArg (· ^ m) hxy
  have hbij : Function.Bijective (fun x : ZMod p => x ^ 3 + (b : ZMod p)) :=
    Finite.injective_iff_bijective.mp fun x y hxy => hinj (add_right_cancel hxy)
  have h := Equiv.sum_comp (Equiv.ofBijective _ hbij) (fun x => quadraticChar (ZMod p) x)
  rw [quadraticChar_sum_zero hF] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

end

theorem cast_ne {p : ℕ} (a : ℤ) (ha : a ≠ 0) (h : a.natAbs < p) : (a : ZMod p) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp h0)
  omega

end P1SS

open P1SS OMA.S_mo_513004_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_513004_c2.main := by
  intro s t hs ht
  have hu : IsUnit ((11 : ℕ) : ZMod 12) := (ZMod.isUnit_iff_coprime 11 12).mpr (by norm_num)
  have hinf := Nat.infinite_setOfPred_prime_and_eq_mod hu
  let N := 5 + ∑ a ∈ s, a.natAbs + ∑ b ∈ t, b.natAbs
  refine (hinf.sdiff (Set.finite_Iic N)).mono ?_
  rintro p ⟨⟨hp, hmod⟩, hN⟩
  have hN' : N < p := not_le.mp hN
  have hm : p % 12 = 11 := (ZMod.natCast_eq_natCast_iff' p 11 12).mp hmod
  have : Fact p.Prime := ⟨hp⟩
  have h5 : 5 ≤ p := by omega
  refine ⟨hp, h5, fun a ha => ?_, fun b hb => ?_⟩
  · have h1 := Finset.single_le_sum (f := fun a : ℤ => a.natAbs) (fun _ _ => Nat.zero_le _) ha
    exact ss_a h5 (by omega) a (cast_ne a (fun h => hs (h ▸ ha)) (by omega))
  · have h1 := Finset.single_le_sum (f := fun a : ℤ => a.natAbs) (fun _ _ => Nat.zero_le _) hb
    exact ss_b h5 (by omega) b (cast_ne b (fun h => ht (h ▸ hb)) (by omega))
