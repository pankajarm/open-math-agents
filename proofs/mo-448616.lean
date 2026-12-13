import OMAStatements.S_mo_448616
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace W31S

open OMA.S_mo_448616

def acgOf {R : Type*} (add : R → R → R) (neg : R → R) (zero : R)
    (h1 : ∀ x y z, add (add x y) z = add x (add y z)) (h2 : ∀ x y, add x y = add y x)
    (h3 : ∀ x, add x zero = x) (h4 : ∀ x, add x (neg x) = zero) : AddCommGroup R where
  add := add
  add_assoc := h1
  zero := zero
  zero_add := fun x => by
    show add zero x = x
    rw [h2]; exact h3 x
  add_zero := h3
  nsmul := @nsmulRec _ ⟨zero⟩ ⟨add⟩
  neg := neg
  zsmul := @zsmulRec _ ⟨zero⟩ ⟨add⟩ ⟨neg⟩ (@nsmulRec _ ⟨zero⟩ ⟨add⟩)
  neg_add_cancel := fun x => by
    show add (neg x) x = zero
    rw [h2]; exact h4 x
  add_comm := h2

def ringOf {R : Type*} (add mul : R → R → R) (neg : R → R) (zero one : R)
    (h1 : ∀ x y z, add (add x y) z = add x (add y z))
    (h2 : ∀ x y, add x y = add y x)
    (h3 : ∀ x, add x zero = x)
    (h4 : ∀ x, add x (neg x) = zero)
    (h5 : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (h6 : ∀ x, mul one x = x)
    (h7 : ∀ x, mul x one = x)
    (h8 : ∀ x, mul zero x = zero)
    (h9 : ∀ x, mul x zero = zero)
    (h10 : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z))
    (h11 : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)) : Ring R :=
  { acgOf add neg zero h1 h2 h3 h4 with
    mul := mul
    one := one
    mul_assoc := h5
    one_mul := h6
    mul_one := h7
    left_distrib := h10
    right_distrib := h11
    zero_mul := h8
    mul_zero := h9
    npow := @npowRec _ ⟨one⟩ ⟨mul⟩ }

theorem part1 {R : Type*} (add mul : R → R → R) (neg : R → R) (zero one : R)
    (dual : R → R)
    (h1 : ∀ x y z, add (add x y) z = add x (add y z))
    (h2 : ∀ x y, add x y = add y x)
    (h3 : ∀ x, add x zero = x)
    (h4 : ∀ x, add x (neg x) = zero)
    (h5 : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (h6 : ∀ x, mul one x = x)
    (h7 : ∀ x, mul x one = x)
    (h8 : ∀ x, mul zero x = zero)
    (h9 : ∀ x, mul x zero = zero)
    (h10 : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z))
    (h11 : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z))
    (d1 : ∀ x y, dual (add x y) = add (dual x) (dual y))
    (d2 : ∀ x, dual (neg x) = neg (dual x))
    (d3 : ∀ x y, dual (mul x y) = mul (dual y) (dual x))
    (d4 : dual one = one) (d5 : dual zero = zero)
    (a b c d t : R) (hs : IsSymp add mul neg one dual a b c d) (ht : dual t = t) :
    IsSymp add mul neg one dual one t zero one ∧
    IsSymp add mul neg one dual
      a (add b (neg (mul a t))) c (add d (neg (mul c t))) ∧
    add (mul a one) (mul (add b (neg (mul a t))) zero) = a ∧
    add (mul a t) (mul (add b (neg (mul a t))) one) = b ∧
    add (mul c one) (mul (add d (neg (mul c t))) zero) = c ∧
    add (mul c t) (mul (add d (neg (mul c t))) one) = d := by
  letI : Ring R := ringOf add mul neg zero one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have eA : ∀ x y, add x y = x + y := fun _ _ => rfl
  have eM : ∀ x y, mul x y = x * y := fun _ _ => rfl
  have eN : ∀ x, neg x = -x := fun _ => rfl
  have eZ : zero = 0 := rfl
  have eO : one = 1 := rfl
  simp only [IsSymp, eA, eM, eN, eZ, eO] at hs d1 d2 d3 d4 d5 ⊢
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hs
  have z1 := sub_eq_zero.mpr H1
  have z2 := sub_eq_zero.mpr H2
  have z3 := sub_eq_zero.mpr H3
  have z4 := sub_eq_zero.mpr H4
  have z5 := sub_eq_zero.mpr H5
  have z6 := sub_eq_zero.mpr H6
  have z7 := sub_eq_zero.mpr H7
  have z8 := sub_eq_zero.mpr H8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [d4, d5, ht]
  · simp only [d1, d2, d3, ht]
    refine ⟨?_, ?_, H3, ?_, ?_, ?_, ?_, ?_⟩
    · apply sub_eq_zero.mp
      calc _ = (dual d * a + -(dual b * c) - 1) - t * (dual c * a - dual a * c) := by
            noncomm_ring
        _ = 0 := by rw [z1, z3]; simp
    · apply sub_eq_zero.mp
      calc _ = (dual d * b - dual b * d) - (dual d * a + -(dual b * c) - 1) * t +
            t * (dual a * d + -(dual c * b) - 1) + t * (dual c * a - dual a * c) * t := by
            noncomm_ring
        _ = 0 := by rw [z1, z2, z3, z4]; simp
    · apply sub_eq_zero.mp
      calc _ = (dual a * d + -(dual c * b) - 1) + (dual c * a - dual a * c) * t := by
            noncomm_ring
        _ = 0 := by rw [z3, z4]; simp
    · apply sub_eq_zero.mp
      calc _ = a * dual d + -(b * dual c) - 1 := by noncomm_ring
        _ = 0 := z5
    · apply sub_eq_zero.mp
      calc _ = a * dual b - b * dual a := by noncomm_ring
        _ = 0 := z6
    · apply sub_eq_zero.mp
      calc _ = c * dual d - d * dual c := by noncomm_ring
        _ = 0 := z7
    · apply sub_eq_zero.mp
      calc _ = d * dual a + -(c * dual b) - 1 := by noncomm_ring
        _ = 0 := z8
  · simp
  · noncomm_ring
  · simp
  · noncomm_ring

theorem part2 (a b c d : Int) (h : a * d - b * c = 1) :
    ∃ t : Int, t ≠ 0 ∧ b - a * t ≠ 0 ∧
      a * (d - c * t) - (b - a * t) * c = 1 ∧
      a * t + (b - a * t) * 1 = b ∧
      c * t + (d - c * t) * 1 = d := by
  by_cases hb : b - a * 1 = 0
  · refine ⟨-1, by norm_num, ?_, by linear_combination h, by ring, by ring⟩
    intro h'
    have ha : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    rw [ha, hb'] at h
    simp at h
  · exact ⟨1, by norm_num, hb, by linear_combination h, by ring, by ring⟩

end W31S

theorem OMA.solution : type_of% @OMA.S_mo_448616.main := by
  refine ⟨?_, W31S.part2, ?_⟩
  · intro R add mul neg zero one dual h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ _ _ _ d1 d2 d3 d4 d5
      a b c d t hs ht
    exact W31S.part1 add mul neg zero one dual h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 d1 d2 d3 d4 d5
      a b c d t hs ht
  · simp only []
    refine ⟨?_, ?_, _, _, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
      (try unfold OMA.S_mo_448616.IsSymp) <;> decide
