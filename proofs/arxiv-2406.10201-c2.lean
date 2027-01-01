import OMAStatements.S_arxiv_2406_10201_c2
import Mathlib

namespace W03Ver4

theorem two_zero {A : Type} [Ring A] [CharP A 2] (x : A) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

/-- If x commutes with y and y * y = 0 then (x + y)^2 = x^2 in characteristic 2. -/
theorem sq_add_nil {A : Type} [Ring A] [CharP A 2] (x y : A) (hxy : x * y = y * x)
    (hy : y * y = 0) : (x + y) ^ 2 = x ^ 2 := by
  rw [sq, sq, add_mul, mul_add, mul_add, hy, ← hxy, add_zero, add_assoc, two_zero, add_zero]

theorem all {A : Type} [Ring A] [CharP A 2] (d : A →+ A)
    (hprod : ∀ a b : A, d (a * b) = d a * b + a * d b) (hdd : ∀ a : A, d (d a) = 0)
    (hc : ∀ a b : A, a * b = b * a + d a * d b) :
    (∀ a b : A, d a * b = b * d a) ∧
    (∀ a b : A, d (a ^ 2) = 0 ∧ a ^ 2 * b = b * a ^ 2) ∧
    (∀ a b : A, (a * b) ^ 2 = a ^ 2 * b ^ 2 + d a * d b * (a * b)) ∧
    (∀ a b : A, (a * b) ^ 4 = a ^ 4 * b ^ 4 ∧ (a + b) ^ 4 = a ^ 4 + b ^ 4) := by
  have dcen : ∀ a b : A, d a * b = b * d a := by
    intro a b
    have := hc (d a) b
    rw [hdd, zero_mul, add_zero] at this
    exact this
  have dsq : ∀ a : A, d a * d a = 0 := by
    intro a
    have := hc a a
    nth_rewrite 1 [← add_zero (a * a)] at this
    exact (add_left_cancel this).symm
  have kcen : ∀ x : A, d x = 0 → ∀ b, x * b = b * x := by
    intro x hx b
    have := hc x b
    rw [hx, zero_mul, add_zero] at this
    exact this
  have sqker : ∀ a : A, d (a ^ 2) = 0 := by
    intro a
    rw [sq, hprod, ← dcen a a, two_zero]
  have sqcen : ∀ a b : A, a ^ 2 * b = b * a ^ 2 := fun a b => kcen _ (sqker a) b
  -- D = d a * d b is central and squares to zero
  have Dcen : ∀ a b c : A, (d a * d b) * c = c * (d a * d b) := by
    intro a b c
    rw [mul_assoc, dcen b c, ← mul_assoc, dcen a c, mul_assoc]
  have Dsq : ∀ a b : A, (d a * d b) * (d a * d b) = 0 := by
    intro a b
    calc d a * d b * (d a * d b) = d a * (d b * d a) * d b := by simp only [mul_assoc]
      _ = d a * (d a * d b) * d b := by rw [dcen b (d a)]
      _ = (d a * d a) * (d b * d b) := by simp only [mul_assoc]
      _ = 0 := by rw [dsq, zero_mul]
  have hba : ∀ a b : A, b * a = a * b + d a * d b := by
    intro a b
    rw [hc a b, add_assoc, two_zero, add_zero]
  have hsq : ∀ a b : A, (a * b) ^ 2 = a ^ 2 * b ^ 2 + d a * d b * (a * b) := by
    intro a b
    calc (a * b) ^ 2 = a * (b * a) * b := by rw [sq]; simp only [mul_assoc]
      _ = a * (a * b) * b + a * (d a * d b) * b := by rw [hba a b, mul_add, add_mul]
      _ = a ^ 2 * b ^ 2 + d a * d b * (a * b) := by
          rw [← Dcen a b a, sq, sq]; simp only [mul_assoc]
  refine ⟨dcen, fun a b => ⟨sqker a, sqcen a b⟩, hsq, fun a b => ⟨?_, ?_⟩⟩
  · have X : (a ^ 2 * b ^ 2) * (d a * d b * (a * b)) = (d a * d b * (a * b)) * (a ^ 2 * b ^ 2) := by
      rw [mul_assoc, sqcen b, ← mul_assoc, sqcen a, mul_assoc]
    have Y : (d a * d b * (a * b)) * (d a * d b * (a * b)) = 0 := by
      calc d a * d b * (a * b) * (d a * d b * (a * b))
          = d a * d b * ((a * b) * (d a * d b)) * (a * b) := by simp only [mul_assoc]
        _ = d a * d b * ((d a * d b) * (a * b)) * (a * b) := by rw [Dcen a b (a * b)]
        _ = (d a * d b * (d a * d b)) * ((a * b) * (a * b)) := by simp only [mul_assoc]
        _ = 0 := by rw [Dsq, zero_mul]
    calc (a * b) ^ 4 = ((a * b) ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (a ^ 2 * b ^ 2) ^ 2 := by rw [hsq, sq_add_nil _ _ X Y]
      _ = a ^ 4 * b ^ 4 := by
          rw [sq, mul_assoc, ← mul_assoc (b ^ 2), ← sqcen a (b ^ 2), mul_assoc, ← mul_assoc,
            ← pow_add, ← pow_add]
  · have e2 : (a + b) ^ 2 = (a ^ 2 + b ^ 2) + d a * d b := by
      rw [sq, add_mul, mul_add, mul_add, hba a b, sq, sq]
      have h := two_zero (a * b)
      calc a * a + a * b + (a * b + d a * d b + b * b)
          = a * a + b * b + d a * d b + (a * b + a * b) := by abel
        _ = a * a + b * b + d a * d b := by rw [h, add_zero]
    have X : (a ^ 2 + b ^ 2) * (d a * d b) = (d a * d b) * (a ^ 2 + b ^ 2) := (Dcen a b _).symm
    calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (a ^ 2 + b ^ 2) ^ 2 := by rw [e2, sq_add_nil _ _ X (Dsq a b)]
      _ = a ^ 4 + b ^ 4 := by
          have h := two_zero (a ^ 2 * b ^ 2)
          rw [sq, add_mul, mul_add, mul_add, ← sqcen a (b ^ 2), ← pow_add, ← pow_add]
          calc a ^ (2 + 2) + a ^ 2 * b ^ 2 + (a ^ 2 * b ^ 2 + b ^ (2 + 2))
              = a ^ 4 + b ^ 4 + (a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2) := by norm_num; abel
            _ = a ^ 4 + b ^ 4 := by rw [h, add_zero]

end W03Ver4

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10201_c2.main := by
  intro A _ _ d hprod hdd hc
  exact W03Ver4.all d hprod hdd hc
