import OMAStatements.S_mo_99687
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

namespace OMA.S_mo_99687

section Alg

variable (A : GDGA)

private lemma add_zero_A (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma neg_add_A (a : A.Carrier) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private lemma add_left_cancel_A {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, neg_add_A, A.zero_add, A.zero_add] at h1
  exact h1

private lemma neg_unique_A {a b : A.Carrier} (h : A.add a b = A.zero) : b = A.neg a := by
  apply add_left_cancel_A A (a := a)
  rw [h, A.add_neg]

private lemma neg_zero_A : A.neg A.zero = A.zero :=
  (neg_unique_A A (A.zero_add A.zero)).symm

private lemma neg_neg_A (a : A.Carrier) : A.neg (A.neg a) = a :=
  (neg_unique_A A (neg_add_A A a)).symm

private lemma neg_add_distrib_A (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply neg_unique_A A
  calc
    A.add (A.add a b) (A.add (A.neg a) (A.neg b))
        = A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := by
          rw [A.add_assoc, ← A.add_assoc b, A.add_comm b (A.neg a), A.add_assoc (A.neg a), ← A.add_assoc]
    _ = A.zero := by rw [A.add_neg, A.add_neg, A.zero_add]

private lemma mul_zero_A (a : A.Carrier) : A.mul a A.zero = A.zero := by
  have h : A.add (A.mul a A.zero) (A.mul a A.zero) = A.add (A.mul a A.zero) A.zero := by
    rw [← A.left_distrib, A.zero_add, add_zero_A]
  exact add_left_cancel_A A h

private lemma zero_mul_A (a : A.Carrier) : A.mul A.zero a = A.zero := by
  have h : A.add (A.mul A.zero a) (A.mul A.zero a) = A.add (A.mul A.zero a) A.zero := by
    rw [← A.right_distrib, A.zero_add, add_zero_A]
  exact add_left_cancel_A A h

private lemma mul_neg_A (a b : A.Carrier) : A.mul a (A.neg b) = A.neg (A.mul a b) := by
  apply neg_unique_A A
  rw [← A.left_distrib, A.add_neg, mul_zero_A]

private lemma neg_mul_A (a b : A.Carrier) : A.mul (A.neg a) b = A.neg (A.mul a b) := by
  apply neg_unique_A A
  rw [← A.right_distrib, A.add_neg, zero_mul_A]

private lemma d_zero_A : A.d A.zero = A.zero := by
  have h : A.add (A.d A.zero) (A.d A.zero) = A.add (A.d A.zero) A.zero := by
    rw [← A.d_add, A.zero_add, add_zero_A]
  exact add_left_cancel_A A h

private lemma d_neg_A (a : A.Carrier) : A.d (A.neg a) = A.neg (A.d a) := by
  apply neg_unique_A A
  rw [← A.d_add, A.add_neg, d_zero_A]

private lemma d_one_A : A.d A.one = A.zero := by
  have h := A.d_leibniz A.one A.one
  rw [A.mul_one, A.mul_one, A.eps_one, A.one_mul] at h
  have h2 : A.add (A.d A.one) A.zero = A.add (A.d A.one) (A.d A.one) := by
    rw [add_zero_A]; exact h
  exact (add_left_cancel_A A h2).symm

private lemma iota_zero_A : A.iota A.zero = A.zero := by
  have h : A.add (A.iota A.zero) (A.iota A.zero) = A.add (A.iota A.zero) A.zero := by
    rw [← A.iota_add, A.zero_add, add_zero_A]
  exact add_left_cancel_A A h

private lemma iota_neg_A (a : A.Carrier) : A.iota (A.neg a) = A.neg (A.iota a) := by
  apply neg_unique_A A
  rw [← A.iota_add, A.add_neg, iota_zero_A]

private lemma d_sub_A (a b : A.Carrier) : A.d (gsub A a b) = gsub A (A.d a) (A.d b) := by
  unfold gsub
  rw [A.d_add, d_neg_A]

private lemma iota_sub_A (a b : A.Carrier) : A.iota (gsub A a b) = gsub A (A.iota a) (A.iota b) := by
  unfold gsub
  rw [A.iota_add, iota_neg_A]

private lemma lie_zero_A : lie A A.zero = A.zero := by
  unfold lie
  rw [iota_zero_A, d_zero_A, iota_zero_A, A.zero_add]

private lemma lie_add_A (a b : A.Carrier) : lie A (A.add a b) = A.add (lie A a) (lie A b) := by
  unfold lie
  rw [A.iota_add, A.d_add, A.d_add, A.iota_add]
  rw [A.add_assoc, ← A.add_assoc (A.d (A.iota b)), A.add_comm (A.d (A.iota b)) (A.iota (A.d a)),
      A.add_assoc (A.iota (A.d a)), ← A.add_assoc]

private lemma lie_neg_A (a : A.Carrier) : lie A (A.neg a) = A.neg (lie A a) := by
  unfold lie
  rw [iota_neg_A, d_neg_A, d_neg_A, iota_neg_A, neg_add_distrib_A]

private lemma lie_sub_A (a b : A.Carrier) : lie A (gsub A a b) = gsub A (lie A a) (lie A b) := by
  unfold gsub
  rw [lie_add_A, lie_neg_A]

private lemma lie_d_A (a : A.Carrier) : lie A (A.d a) = A.d (lie A a) := by
  unfold lie
  rw [A.d_d, iota_zero_A, add_zero_A, A.d_add, A.d_d, A.zero_add]

private lemma lie_iota_A (a : A.Carrier) : lie A (A.iota a) = A.iota (lie A a) := by
  unfold lie
  rw [A.iota_iota, d_zero_A, A.zero_add, A.iota_add, A.iota_iota, add_zero_A]

private lemma lie_mul_A (a b : A.Carrier) :
    lie A (A.mul a b) = A.add (A.mul (lie A a) b) (A.mul a (lie A b)) := by
  unfold lie
  rw [A.iota_leibniz, A.d_add, A.d_leibniz, A.d_leibniz, A.eps_iota, A.eps_eps]
  rw [A.d_leibniz, A.iota_add, A.iota_leibniz, A.iota_leibniz, A.eps_d, A.eps_eps]
  rw [A.right_distrib, A.left_distrib]
  -- Cancel the two cross terms: (-iota (eps a)) * d b and (-d (eps a)) * iota b
  -- Wait: A.mul (A.neg (A.iota (A.eps a))) (A.d b) vs A.mul (A.eps (A.d a))? No, let's check:
  -- d(iota(a)*b) = d(iota a)*b + eps(iota a)*d(b) = d(iota a)*b + (-iota(eps a))*d(b)
  -- d(eps(a)*iota(b)) = d(eps a)*iota(b) + eps(eps a)*d(iota b) = d(eps a)*iota(b) + a*d(iota b)
  -- iota(d(a)*b) = iota(d a)*b + eps(d a)*iota(b) = iota(d a)*b + (-d(eps a))*iota(b)
  -- iota(eps(a)*d(b)) = iota(eps a)*d(b) + eps(eps a)*iota(d b) = iota(eps a)*d(b) + a*iota(d b)
  rw [neg_mul_A, neg_mul_A]
  -- Now we have:
  -- ((d(iota a)*b + -(iota(eps a)*d b)) + (d(eps a)*iota b + a*d(iota b))) +
  -- ((iota(d a)*b + -(d(eps a)*iota b)) + (iota(eps a)*d b + a*iota(d b)))
  -- = (d(iota a)*b + iota(d a)*b) + (a*d(iota b) + a*iota(d b))
  set x1 := A.mul (A.d (A.iota a)) b
  set x2 := A.mul (A.iota (A.eps a)) (A.d b)
  set x3 := A.mul (A.d (A.eps a)) (A.iota b)
  set x4 := A.mul a (A.d (A.iota b))
  set x5 := A.mul (A.iota (A.d a)) b
  set x6 := A.mul a (A.iota (A.d b))
  -- Rearrange by commutativity and associativity of A.add
  have hcancel : ∀ u v w z : A.Carrier,
      A.add (A.add u (A.neg v)) (A.add w v) = A.add u w := by
    intro u v w z
    rw [A.add_assoc u, ← A.add_assoc (A.neg v), A.add_comm (A.neg v) w, A.add_assoc w, neg_add_A, add_zero_A]
  calc
    A.add (A.add (A.add x1 (A.neg x2)) (A.add x3 x4))
          (A.add (A.add x5 (A.neg x3)) (A.add x2 x6))
        = A.add (A.add (A.add x1 (A.neg x2)) (A.add x2 x6))
                (A.add (A.add x3 x4) (A.add x5 (A.neg x3))) := by
          rw [A.add_assoc, ← A.add_assoc (A.add x3 x4), A.add_comm (A.add x3 x4) (A.add x5 (A.neg x3)),
              A.add_assoc (A.add x5 (A.neg x3)), A.add_comm (A.add x3 x4) (A.add x2 x6),
              ← A.add_assoc (A.add x5 (A.neg x3)), A.add_comm (A.add x5 (A.neg x3)) (A.add x2 x6),
              A.add_assoc (A.add x2 x6), A.add_comm (A.add x5 (A.neg x3)) (A.add x3 x4), ← A.add_assoc]
    _ = A.add (A.add x1 x6) (A.add x4 x5) := by
          have hA : A.add (A.add x1 (A.neg x2)) (A.add x2 x6) = A.add x1 x6 := by
            rw [A.add_assoc, ← A.add_assoc (A.neg x2), neg_add_A, A.zero_add]
          have hB : A.add (A.add x3 x4) (A.add x5 (A.neg x3)) = A.add x4 x5 := by
            rw [A.add_comm x3 x4, A.add_assoc, ← A.add_assoc x3, A.add_comm x3 x5, A.add_assoc x5,
                A.add_neg, add_zero_A]
          rw [hA, hB]
    _ = A.add (A.add x1 x5) (A.add x4 x6) := by
          rw [A.add_assoc, ← A.add_assoc x6, A.add_comm x6 x4, A.add_assoc x4, A.add_comm x6 x5,
              ← A.add_assoc x4, A.add_comm x4 x5, A.add_assoc x5, A.add_comm x4 x6, ← A.add_assoc]

private lemma sumNat_zero_A (n : Nat) : sumNat A n (fun _ => A.zero) = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih, A.zero_add]

private lemma sumNat_congr_A (n : Nat) (f g : Nat → A.Carrier) (h : ∀ k, k < n → f k = g k) :
    sumNat A n f = sumNat A n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private lemma sumNat_add_A (n : Nat) (f g : Nat → A.Carrier) :
    sumNat A n (fun k => A.add (f k) (g k)) = A.add (sumNat A n f) (sumNat A n g) := by
  induction n with
  | zero => simp only [sumNat, A.zero_add]
  | succ n ih =>
    simp only [sumNat, ih]
    rw [A.add_assoc, ← A.add_assoc (sumNat A n g), A.add_comm (sumNat A n g) (f n),
        A.add_assoc (f n), ← A.add_assoc]

private lemma sumNat_neg_A (n : Nat) (f : Nat → A.Carrier) :
    sumNat A n (fun k => A.neg (f k)) = A.neg (sumNat A n f) := by
  induction n with
  | zero => simp only [sumNat, neg_zero_A]
  | succ n ih => simp only [sumNat, ih, neg_add_distrib_A]

private lemma sumNat_sub_A (n : Nat) (f g : Nat → A.Carrier) :
    sumNat A n (fun k => gsub A (f k) (g k)) = gsub A (sumNat A n f) (sumNat A n g) := by
  unfold gsub
  rw [sumNat_add_A, sumNat_neg_A]

private lemma d_sumNat_A (n : Nat) (f : Nat → A.Carrier) :
    A.d (sumNat A n f) = sumNat A n (fun k => A.d (f k)) := by
  induction n with
  | zero => exact d_zero_A A
  | succ n ih => simp only [sumNat, A.d_add, ih]

private lemma iota_sumNat_A (n : Nat) (f : Nat → A.Carrier) :
    A.iota (sumNat A n f) = sumNat A n (fun k => A.iota (f k)) := by
  induction n with
  | zero => exact iota_zero_A A
  | succ n ih => simp only [sumNat, A.iota_add, ih]

private lemma lie_sumNat_A (n : Nat) (f : Nat → A.Carrier) :
    lie A (sumNat A n f) = sumNat A n (fun k => lie A (f k)) := by
  induction n with
  | zero => exact lie_zero_A A
  | succ n ih => simp only [sumNat, lie_add_A, ih]

private lemma sumNat_shift_A (n : Nat) (f : Nat → A.Carrier) :
    sumNat A (n + 1) f = A.add (f 0) (sumNat A n (fun k => f (k + 1))) := by
  induction n with
  | zero => simp only [sumNat, A.zero_add, add_zero_A]
  | succ n ih =>
    change A.add (sumNat A (n + 1) f) (f (n + 1)) =
      A.add (f 0) (A.add (sumNat A n (fun k => f (k + 1))) (f (n + 1)))
    rw [ih, A.add_assoc]

private lemma sumNat_telescope_A (n : Nat) (f : Nat → A.Carrier) :
    gsub A (sumNat A n (fun k => f (k + 1))) (sumNat A n f) = gsub A (f n) (f 0) := by
  induction n with
  | zero =>
    simp only [sumNat, gsub, A.add_neg]
  | succ n ih =>
    simp only [sumNat]
    -- (S1 + f(n+1)) - (S0 + f(n)) = (S1 - S0) + (f(n+1) - f(n))
    have h1 : gsub A (A.add (sumNat A n (fun k => f (k + 1))) (f (n + 1)))
                     (A.add (sumNat A n f) (f n)) =
              A.add (gsub A (sumNat A n (fun k => f (k + 1))) (sumNat A n f))
                    (gsub A (f (n + 1)) (f n)) := by
      unfold gsub
      rw [neg_add_distrib_A]
      rw [A.add_assoc, ← A.add_assoc (f (n + 1)), A.add_comm (f (n + 1)) (A.neg (sumNat A n f)),
          A.add_assoc (A.neg (sumNat A n f)), ← A.add_assoc]
    rw [h1, ih]
    unfold gsub
    rw [A.add_assoc, ← A.add_assoc (A.neg (f 0)), A.add_comm (A.neg (f 0)) (f (n + 1)),
        A.add_assoc (f (n + 1)), A.add_comm (A.neg (f 0)) (A.neg (f n)),
        ← A.add_assoc (f (n + 1)), ← A.add_assoc, A.add_comm (f n),
        A.add_assoc (f (n + 1)), neg_add_A, add_zero_A]

end Alg

private lemma part1 :
    ∀ (A : GDGA),
      (∀ w : A.Carrier, IsInv A w → IsInv A (A.d w)) ∧
      (∀ w : A.Carrier, IsBasic A w → IsBasic A (A.d w)) ∧
      (∀ p : Poly A, IsInvPoly A p → IsInvPoly A (cartanDiff A p)) ∧
      (∀ p : Poly A, IsInvPoly A p → ∀ k : Nat, (cartanDiff A (cartanDiff A p)).coeff k = A.zero) := by
  intro A
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    unfold IsInv at *
    rw [lie_d_A, hw, d_zero_A]
  · intro w ⟨hi, hl⟩
    refine ⟨?_, ?_⟩
    · unfold lie at hl
      rw [hi, d_zero_A, A.zero_add] at hl
      exact hl
    · rw [lie_d_A, hl, d_zero_A]
  · intro p hp k
    simp only [cartanDiff]
    split_ifs with hk
    · unfold IsInv; rw [lie_d_A, hp 0, d_zero_A]
    · unfold IsInv
      rw [lie_sub_A, lie_d_A, lie_iota_A, hp k, hp (k - 1), d_zero_A, iota_zero_A]
      unfold gsub; rw [neg_zero_A, A.zero_add]
  · intro p hp k
    simp only [cartanDiff]
    by_cases hk0 : k = 0
    · simp only [hk0, ite_true, A.d_d]
    · simp only [hk0, ite_false]
      by_cases hk1 : k = 1
      · subst hk1
        simp only [Nat.sub_self, ite_true]
        rw [d_sub_A, A.d_d]
        unfold gsub
        rw [A.zero_add, ← neg_add_distrib_A]
        have hlie : lie A (p.coeff 0) = A.zero := hp 0
        unfold lie at hlie
        rw [hlie, neg_zero_A]
      · have hk1' : k - 1 ≠ 0 := by omega
        simp only [hk1', ite_false]
        rw [d_sub_A, A.d_d, iota_sub_A, A.iota_iota]
        unfold gsub
        rw [A.zero_add, neg_zero_A, add_zero_A, ← neg_add_distrib_A]
        have hlie : lie A (p.coeff (k - 1)) = A.zero := hp (k - 1)
        unfold lie at hlie
        rw [hlie, neg_zero_A]

private lemma part2 :
    ∀ (A : GDGA) (w : A.Carrier),
      IsBasic A w →
        IsInvPoly A (cartanIncl A w) ∧
        ∀ k : Nat, (cartanDiff A (cartanIncl A w)).coeff k = (cartanIncl A (A.d w)).coeff k := by
  intro A w ⟨hi, hl⟩
  refine ⟨?_, ?_⟩
  · intro k
    simp only [cartanIncl]
    split_ifs
    · exact hl
    · exact lie_zero_A A
  · intro k
    simp only [cartanDiff, cartanIncl]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ite_false]
      by_cases hk1 : k = 1
      · subst hk1
        simp only [Nat.sub_self, ite_true]
        rw [d_zero_A, hi]
        unfold gsub; rw [neg_zero_A, A.zero_add]
      · have hk1' : k - 1 ≠ 0 := by omega
        simp only [hk1', ite_false]
        rw [d_zero_A, iota_zero_A]
        unfold gsub; rw [neg_zero_A, A.zero_add]

section CartanIso

variable (A : GDGA) (θ : A.Carrier) (hθ : IsConnection A θ)
include hθ

private lemma F_even : A.eps (A.d θ) = A.d θ := by
  rw [A.eps_d, hθ.1, d_neg_A, neg_neg_A]

private lemma F_iota : A.iota (A.d θ) = A.zero := by
  have h := hθ.2.2
  unfold lie at h
  rw [hθ.2.1, d_one_A, A.zero_add] at h
  exact h

private lemma F_basic : IsBasic A (A.d θ) := by
  refine ⟨F_iota A θ hθ, ?_⟩
  unfold lie
  rw [F_iota A θ hθ, d_zero_A, A.d_d, iota_zero_A, A.zero_add]

private lemma powF_props (k : Nat) :
    A.eps (powA A (A.d θ) k) = powA A (A.d θ) k ∧
    A.d (powA A (A.d θ) k) = A.zero ∧
    A.iota (powA A (A.d θ) k) = A.zero ∧
    lie A (powA A (A.d θ) k) = A.zero := by
  induction k with
  | zero =>
    refine ⟨A.eps_one, d_one_A A, ?_, ?_⟩
    · have h := A.iota_leibniz A.one A.one
      rw [A.mul_one, A.mul_one, A.eps_one, A.one_mul] at h
      have h2 : A.add (A.iota A.one) A.zero = A.add (A.iota A.one) (A.iota A.one) := by
        rw [add_zero_A]; exact h
      exact (add_left_cancel_A A h2).symm
    · unfold lie
      have hi1 : A.iota A.one = A.zero := by
        have h := A.iota_leibniz A.one A.one
        rw [A.mul_one, A.mul_one, A.eps_one, A.one_mul] at h
        have h2 : A.add (A.iota A.one) A.zero = A.add (A.iota A.one) (A.iota A.one) := by
          rw [add_zero_A]; exact h
        exact (add_left_cancel_A A h2).symm
      simp only [powA]
      rw [hi1, d_zero_A, d_one_A, iota_zero_A, A.zero_add]
  | succ k ih =>
    rcases ih with ⟨ihe, ihd, ihi, _⟩
    simp only [powA]
    have he : A.eps (A.mul (powA A (A.d θ) k) (A.d θ)) = A.mul (powA A (A.d θ) k) (A.d θ) := by
      rw [A.eps_mul, ihe, F_even A θ hθ]
    have hd : A.d (A.mul (powA A (A.d θ) k) (A.d θ)) = A.zero := by
      rw [A.d_leibniz, ihd, zero_mul_A, A.d_d, mul_zero_A, A.zero_add]
    have hi : A.iota (A.mul (powA A (A.d θ) k) (A.d θ)) = A.zero := by
      rw [A.iota_leibniz, ihi, zero_mul_A, F_iota A θ hθ, mul_zero_A, A.zero_add]
    refine ⟨he, hd, hi, ?_⟩
    unfold lie; rw [hi, hd, d_zero_A, iota_zero_A, A.zero_add]

private lemma horiz_iota (w : A.Carrier) : A.iota (horiz A θ w) = A.zero := by
  unfold horiz
  rw [iota_sub_A, A.iota_leibniz, hθ.2.1, A.one_mul, A.iota_iota, mul_zero_A, add_zero_A]
  unfold gsub
  exact A.add_neg (A.iota w)

private lemma d_horiz (w : A.Carrier) (hw : IsInv A w) :
    A.d (horiz A θ w) = gsub A (horiz A θ (A.d w)) (A.mul (A.iota w) (A.d θ)) := by
  unfold horiz
  rw [d_sub_A, A.d_leibniz, hθ.1, neg_mul_A]
  have hdw : A.d (A.iota w) = A.neg (A.iota (A.d w)) := by
    apply neg_unique_A A
    rw [A.add_comm]
    exact hw
  rw [hdw, mul_neg_A, neg_neg_A]
  have hcomm : A.mul (A.d θ) (A.iota w) = A.mul (A.iota w) (A.d θ) :=
    A.even_comm (A.d θ) (A.iota w) (F_even A θ hθ)
  rw [hcomm]
  unfold gsub
  rw [neg_add_distrib_A, A.add_comm (A.neg (A.mul (A.iota w) (A.d θ))) (A.neg (A.mul θ (A.iota (A.d w)))),
      ← A.add_assoc]

private lemma horiz_basic (w : A.Carrier) (hw : IsInv A w) : IsBasic A (horiz A θ w) := by
  refine ⟨horiz_iota A θ hθ w, ?_⟩
  unfold lie
  rw [horiz_iota A θ hθ w, d_zero_A, A.zero_add]
  rw [d_horiz A θ hθ w hw, iota_sub_A, horiz_iota A θ hθ (A.d w),
      A.iota_leibniz, A.iota_iota, zero_mul_A, F_iota A θ hθ, mul_zero_A, A.zero_add]
  unfold gsub; rw [neg_zero_A, A.zero_add]

private lemma horiz_of_iota_zero (w : A.Carrier) (hw : A.iota w = A.zero) :
    horiz A θ w = w := by
  unfold horiz gsub
  rw [hw, mul_zero_A, neg_zero_A, add_zero_A]

private lemma cartanRetract_basic (p : Poly A) (hp : IsInvPoly A p) :
    IsBasic A (cartanRetract A θ p) := by
  unfold cartanRetract
  refine ⟨?_, ?_⟩
  · rw [iota_sumNat_A]
    rw [sumNat_congr_A A p.deg _ (fun _ => A.zero)]
    · exact sumNat_zero_A A p.deg
    · intro k _
      rw [A.iota_leibniz, horiz_iota A θ hθ (p.coeff k), zero_mul_A,
          (powF_props A θ hθ k).2.2.1, mul_zero_A, A.zero_add]
  · rw [lie_sumNat_A]
    rw [sumNat_congr_A A p.deg _ (fun _ => A.zero)]
    · exact sumNat_zero_A A p.deg
    · intro k _
      rw [lie_mul_A, (horiz_basic A θ hθ (p.coeff k) (hp k)).2, zero_mul_A,
          (powF_props A θ hθ k).2.2.2, mul_zero_A, A.zero_add]

private lemma cartanRetract_cochain (p : Poly A) (hp : IsInvPoly A p) :
    A.d (cartanRetract A θ p) = cartanRetract A θ (cartanDiff A p) := by
  unfold cartanRetract
  rw [d_sumNat_A]
  have hterm : ∀ k, A.d (A.mul (horiz A θ (p.coeff k)) (powA A (A.d θ) k)) =
      gsub A (A.mul (horiz A θ (A.d (p.coeff k))) (powA A (A.d θ) k))
             (A.mul (A.iota (p.coeff k)) (powA A (A.d θ) (k + 1))) := by
    intro k
    rw [A.d_leibniz, (powF_props A θ hθ k).2.1, mul_zero_A, add_zero_A, d_horiz A θ hθ (p.coeff k) (hp k)]
    unfold gsub
    rw [A.right_distrib, neg_mul_A, A.mul_assoc]
    have hcomm : A.mul (A.d θ) (powA A (A.d θ) k) = powA A (A.d θ) (k + 1) := by
      simp only [powA]
      exact A.even_comm (A.d θ) (powA A (A.d θ) k) (F_even A θ hθ)
    rw [hcomm]
  rw [sumNat_congr_A A p.deg _ _ (fun k _ => hterm k), sumNat_sub_A]
  -- Now expand RHS: sumNat A (p.deg + 1) (fun k => horiz (d_G p)_k * F^k)
  simp only [cartanDiff]
  rw [sumNat_shift_A]
  simp only [ite_true]
  have hrhs : ∀ k, k < p.deg →
      A.mul (horiz A θ (if k + 1 = 0 then A.d (p.coeff 0) else gsub A (A.d (p.coeff (k + 1))) (A.iota (p.coeff (k + 1 - 1)))))
            (powA A (A.d θ) (k + 1)) =
      gsub A (A.mul (horiz A θ (A.d (p.coeff (k + 1)))) (powA A (A.d θ) (k + 1)))
             (A.mul (A.iota (p.coeff k)) (powA A (A.d θ) (k + 1))) := by
    intro k _
    have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [if_neg hne, Nat.add_sub_cancel]
    have hlin : horiz A θ (gsub A (A.d (p.coeff (k + 1))) (A.iota (p.coeff k))) =
        gsub A (horiz A θ (A.d (p.coeff (k + 1)))) (A.iota (p.coeff k)) := by
      unfold horiz
      rw [iota_sub_A, A.iota_iota]
      unfold gsub
      rw [neg_zero_A, add_zero_A, A.add_assoc, A.add_comm (A.neg (A.iota (p.coeff k))), ← A.add_assoc]
    rw [hlin]
    unfold gsub
    rw [A.right_distrib, neg_mul_A]
  rw [sumNat_congr_A A p.deg _ _ hrhs, sumNat_sub_A]
  -- Need: sum_{k=0}^{n-1} f k - sum_{k=0}^{n-1} g k = f 0 + (sum_{k=0}^{n-1} f(k+1) - sum_{k=0}^{n-1} g k)
  -- where f n = 0!
  have hfn : A.mul (horiz A θ (A.d (p.coeff p.deg))) (powA A (A.d θ) p.deg) = A.zero := by
    rw [p.vanish p.deg (le_refl _), d_zero_A, horiz_of_iota_zero A θ hθ A.zero (iota_zero_A A), zero_mul_A]
  have hshift : sumNat A p.deg (fun k => A.mul (horiz A θ (A.d (p.coeff k))) (powA A (A.d θ) k)) =
      A.add (A.mul (horiz A θ (A.d (p.coeff 0))) (powA A (A.d θ) 0))
            (sumNat A p.deg (fun k => A.mul (horiz A θ (A.d (p.coeff (k + 1)))) (powA A (A.d θ) (k + 1)))) := by
    have h1 := sumNat_shift_A A p.deg (fun k => A.mul (horiz A θ (A.d (p.coeff k))) (powA A (A.d θ) k))
    simp only [sumNat] at h1
    rw [hfn, add_zero_A] at h1
    exact h1
  rw [hshift]
  unfold gsub
  rw [A.add_assoc]

private lemma cartanRetract_incl (w : A.Carrier) (hw : IsBasic A w) :
    cartanRetract A θ (cartanIncl A w) = w := by
  simp only [cartanRetract, cartanIncl, sumNat, powA, ite_true, A.zero_add, A.mul_one]
  exact horiz_of_iota_zero A θ hθ w hw.1

private lemma cartanHomotopy_inv (p : Poly A) (hp : IsInvPoly A p) :
    IsInvPoly A (cartanHomotopy A θ p) := by
  intro m
  simp only [cartanHomotopy]
  split_ifs
  · unfold IsInv
    rw [lie_sumNat_A]
    rw [sumNat_congr_A A p.deg _ (fun _ => A.zero)]
    · exact sumNat_zero_A A p.deg
    · intro j _
      rw [lie_mul_A, lie_mul_A, hθ.2.2, zero_mul_A, hp (m + 1 + j), mul_zero_A, A.zero_add,
          zero_mul_A, (powF_props A θ hθ j).2.2.2, mul_zero_A, A.zero_add]
  · exact lie_zero_A A

omit hθ in
private lemma cartanHomotopy_coeff_eq (p : Poly A) (m : Nat) :
    (cartanHomotopy A θ p).coeff m =
      sumNat A p.deg (fun j => A.mul (A.mul θ (p.coeff (m + 1 + j))) (powA A (A.d θ) j)) := by
  simp only [cartanHomotopy]
  split_ifs with hm
  · rfl
  · symm
    rw [sumNat_congr_A A p.deg _ (fun _ => A.zero)]
    · exact sumNat_zero_A A p.deg
    · intro j _
      rw [p.vanish (m + 1 + j) (by omega), mul_zero_A, zero_mul_A]

private lemma cartanHomotopy_eq (p : Poly A) (m : Nat) :
    A.add ((cartanDiff A (cartanHomotopy A θ p)).coeff m)
          ((cartanHomotopy A θ (cartanDiff A p)).coeff m) =
    gsub A ((cartanIncl A (cartanRetract A θ p)).coeff m) (p.coeff m) := by
  have hd_term : ∀ (w : A.Carrier) (j : Nat),
      A.d (A.mul (A.mul θ w) (powA A (A.d θ) j)) =
      gsub A (A.mul w (powA A (A.d θ) (j + 1))) (A.mul (A.mul θ (A.d w)) (powA A (A.d θ) j)) := by
    intro w j
    rw [A.d_leibniz, (powF_props A θ hθ j).2.1, mul_zero_A, add_zero_A,
        A.d_leibniz, hθ.1, neg_mul_A, A.right_distrib, neg_mul_A]
    have hcomm : A.mul (A.mul (A.d θ) w) (powA A (A.d θ) j) = A.mul w (powA A (A.d θ) (j + 1)) := by
      rw [A.even_comm (A.d θ) w (F_even A θ hθ), A.mul_assoc]
      have hcomm2 : A.mul (A.d θ) (powA A (A.d θ) j) = powA A (A.d θ) (j + 1) := by
        simp only [powA]; exact A.even_comm (A.d θ) (powA A (A.d θ) j) (F_even A θ hθ)
      rw [hcomm2]
    rw [hcomm]; rfl
  have hi_term : ∀ (w : A.Carrier) (j : Nat),
      A.iota (A.mul (A.mul θ w) (powA A (A.d θ) j)) =
      gsub A (A.mul w (powA A (A.d θ) j)) (A.mul (A.mul θ (A.iota w)) (powA A (A.d θ) j)) := by
    intro w j
    rw [A.iota_leibniz, (powF_props A θ hθ j).2.2.1, mul_zero_A, add_zero_A,
        A.iota_leibniz, hθ.2.1, A.one_mul, hθ.1, neg_mul_A, A.right_distrib, neg_mul_A]
    rfl
  have hKd : (cartanHomotopy A θ (cartanDiff A p)).coeff m =
      gsub A (sumNat A p.deg (fun j => A.mul (A.mul θ (A.d (p.coeff (m + 1 + j)))) (powA A (A.d θ) j)))
             (sumNat A p.deg (fun j => A.mul (A.mul θ (A.iota (p.coeff (m + j)))) (powA A (A.d θ) j))) := by
    rw [cartanHomotopy_coeff_eq]
    simp only [cartanDiff]
    have hlast : A.mul (A.mul θ (if m + 1 + p.deg = 0 then A.d (p.coeff 0)
        else gsub A (A.d (p.coeff (m + 1 + p.deg))) (A.iota (p.coeff (m + 1 + p.deg - 1)))))
        (powA A (A.d θ) p.deg) = A.zero := by
      have hne : m + 1 + p.deg ≠ 0 := by omega
      rw [if_neg hne, p.vanish (m + 1 + p.deg) (by omega), p.vanish (m + 1 + p.deg - 1) (by omega),
          d_zero_A, iota_zero_A]
      unfold gsub; rw [neg_zero_A, A.zero_add, mul_zero_A, zero_mul_A]
    simp only [sumNat]
    rw [hlast, add_zero_A]
    have hcongr : ∀ j, j < p.deg →
        A.mul (A.mul θ (if m + 1 + j = 0 then A.d (p.coeff 0)
            else gsub A (A.d (p.coeff (m + 1 + j))) (A.iota (p.coeff (m + 1 + j - 1)))))
          (powA A (A.d θ) j) =
        gsub A (A.mul (A.mul θ (A.d (p.coeff (m + 1 + j)))) (powA A (A.d θ) j))
               (A.mul (A.mul θ (A.iota (p.coeff (m + j)))) (powA A (A.d θ) j)) := by
      intro j _
      have hne : m + 1 + j ≠ 0 := by omega
      have hidx : m + 1 + j - 1 = m + j := by omega
      rw [if_neg hne, hidx]
      unfold gsub
      rw [A.left_distrib, mul_neg_A, A.right_distrib, neg_mul_A]
    rw [sumNat_congr_A A p.deg _ _ hcongr, sumNat_sub_A]
  rw [hKd]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [cartanDiff, cartanIncl, ite_true]
    rw [cartanHomotopy_coeff_eq, d_sumNat_A,
        sumNat_congr_A A p.deg _ _ (fun j _ => hd_term (p.coeff (0 + 1 + j)) j), sumNat_sub_A]
    -- (A1 - B) + (B - C) = A1 - C
    have hcancel : ∀ x y z : A.Carrier, A.add (gsub A x y) (gsub A y z) = gsub A x z := by
      intro x y z; unfold gsub
      rw [A.add_assoc, ← A.add_assoc (A.neg y), neg_add_A, A.zero_add]
    rw [hcancel]
    -- A1 = sum_{j=0}^{n-1} w_{j+1} * F^{j+1}, C = sum_{j=0}^{n-1} (theta * iota w_j) * F^j
    -- RHS = sum_{j=0}^{n-1} (w_j - theta * iota w_j) * F^j - w_0
    unfold cartanRetract
    have hrhs_split : sumNat A p.deg (fun k => A.mul (horiz A θ (p.coeff k)) (powA A (A.d θ) k)) =
        gsub A (sumNat A p.deg (fun k => A.mul (p.coeff k) (powA A (A.d θ) k)))
               (sumNat A p.deg (fun k => A.mul (A.mul θ (A.iota (p.coeff k))) (powA A (A.d θ) k))) := by
      rw [← sumNat_sub_A]
      apply sumNat_congr_A
      intro k _
      unfold horiz gsub
      rw [A.right_distrib, neg_mul_A]
    rw [hrhs_split]
    -- Need: sum_{j=0}^{n-1} w_{j+1} * F^{j+1} - C = (sum_{k=0}^{n-1} w_k * F^k - C) - w_0
    have hsum_eq : gsub A (sumNat A p.deg (fun k => A.mul (p.coeff k) (powA A (A.d θ) k))) (p.coeff 0) =
        sumNat A p.deg (fun j => A.mul (p.coeff (0 + 1 + j)) (powA A (A.d θ) (j + 1))) := by
      have h1 := sumNat_shift_A A p.deg (fun k => A.mul (p.coeff k) (powA A (A.d θ) k))
      simp only [sumNat] at h1
      rw [p.vanish p.deg (le_refl _), zero_mul_A, add_zero_A] at h1
      rw [h1]
      simp only [powA, A.mul_one]
      unfold gsub
      rw [A.add_comm (p.coeff 0), A.add_assoc, A.add_neg, add_zero_A]
      apply sumNat_congr_A
      intro j _
      have : j + 1 = 0 + 1 + j := by omega
      rw [this]
    have hrearr : ∀ u v w : A.Carrier, gsub A (gsub A u v) w = gsub A (gsub A u w) v := by
      intro u v w; unfold gsub
      rw [A.add_assoc, A.add_comm (A.neg v) (A.neg w), ← A.add_assoc]
    rw [hrearr, hsum_eq]
    congr 1
    apply sumNat_congr_A
    intro j _
    simp
  · simp only [cartanDiff, cartanIncl, hm0, ite_false]
    rw [cartanHomotopy_coeff_eq, cartanHomotopy_coeff_eq, d_sumNat_A, iota_sumNat_A,
        sumNat_congr_A A p.deg _ _ (fun j _ => hd_term (p.coeff (m + 1 + j)) j),
        sumNat_congr_A A p.deg _ _ (fun j _ => hi_term (p.coeff (m - 1 + 1 + j)) j),
        sumNat_sub_A, sumNat_sub_A]
    have hidx_eq : ∀ j, m - 1 + 1 + j = m + j := fun j => by omega
    rw [sumNat_congr_A A p.deg (fun j => A.mul (p.coeff (m - 1 + 1 + j)) (powA A (A.d θ) j))
          (fun j => A.mul (p.coeff (m + j)) (powA A (A.d θ) j)) (fun j _ => by rw [hidx_eq j])]
    rw [sumNat_congr_A A p.deg (fun j => A.mul (A.mul θ (A.iota (p.coeff (m - 1 + 1 + j)))) (powA A (A.d θ) j))
          (fun j => A.mul (A.mul θ (A.iota (p.coeff (m + j)))) (powA A (A.d θ) j)) (fun j _ => by rw [hidx_eq j])]
    -- ((A1 - B) - (A0 - C)) + (B - C) = A1 - A0
    have hcancel : ∀ a1 b a0 c : A.Carrier,
        A.add (gsub A (gsub A a1 b) (gsub A a0 c)) (gsub A b c) = gsub A a1 a0 := by
      intro a1 b a0 c
      unfold gsub
      rw [neg_add_distrib_A, neg_neg_A]
      -- ((a1 + -b) + (-a0 + c)) + (b + -c) = a1 + -a0
      calc
        A.add (A.add (A.add a1 (A.neg b)) (A.add (A.neg a0) c)) (A.add b (A.neg c))
            = A.add (A.add (A.add a1 (A.neg a0)) (A.add (A.neg b) c)) (A.add b (A.neg c)) := by
              congr 1
              rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) (A.neg a0),
                  A.add_assoc (A.neg a0), ← A.add_assoc]
        _ = A.add (A.add a1 (A.neg a0)) (A.add (A.add (A.neg b) c) (A.add b (A.neg c))) := by
              rw [A.add_assoc]
        _ = A.add (A.add a1 (A.neg a0)) A.zero := by
              congr 1
              rw [A.add_assoc, ← A.add_assoc c, A.add_comm c b, A.add_assoc b, A.add_neg, add_zero_A, neg_add_A]
        _ = A.add a1 (A.neg a0) := add_zero_A A _
    rw [hcancel]
    have htele := sumNat_telescope_A A p.deg (fun j => A.mul (p.coeff (m + j)) (powA A (A.d θ) j))
    have hcongr_shift : sumNat A p.deg (fun j => A.mul (p.coeff (m + 1 + j)) (powA A (A.d θ) (j + 1))) =
        sumNat A p.deg (fun j => A.mul (p.coeff (m + (j + 1))) (powA A (A.d θ) (j + 1))) := by
      apply sumNat_congr_A
      intro j _
      rw [show m + 1 + j = m + (j + 1) by omega]
    rw [hcongr_shift, htele]
    rw [p.vanish (m + p.deg) (by omega), zero_mul_A]
    simp only [Nat.add_zero, powA, A.mul_one]

end CartanIso

private lemma part3 :
    ∀ (A : GDGA) (θ : A.Carrier),
      IsConnection A θ →
        IsBasic A (A.d θ) ∧
        A.d (A.d θ) = A.zero ∧
        (∀ w : A.Carrier, IsInv A w → IsBasic A (horiz A θ w)) ∧
        (∀ p : Poly A, IsInvPoly A p → IsBasic A (cartanRetract A θ p)) ∧
        (∀ p : Poly A, IsInvPoly A p → A.d (cartanRetract A θ p) = cartanRetract A θ (cartanDiff A p)) ∧
        (∀ w : A.Carrier, IsBasic A w → cartanRetract A θ (cartanIncl A w) = w) ∧
        (∀ p : Poly A, IsInvPoly A p → IsInvPoly A (cartanHomotopy A θ p)) ∧
        (∀ p : Poly A, IsInvPoly A p → ∀ m : Nat,
          A.add ((cartanDiff A (cartanHomotopy A θ p)).coeff m)
                ((cartanHomotopy A θ (cartanDiff A p)).coeff m) =
          gsub A ((cartanIncl A (cartanRetract A θ p)).coeff m) (p.coeff m)) := by
  intro A θ hθ
  exact ⟨F_basic A θ hθ, A.d_d θ, horiz_basic A θ hθ, cartanRetract_basic A θ hθ,
         cartanRetract_cochain A θ hθ, cartanRetract_incl A θ hθ,
         cartanHomotopy_inv A θ hθ, fun p _ m => cartanHomotopy_eq A θ hθ p m⟩

private def pointGDGA : GDGA where
  Carrier := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  eps := id
  d := fun _ => 0
  iota := fun _ => 0
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := fun a => by omega
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  eps_add := fun _ _ => rfl
  eps_one := rfl
  eps_mul := fun _ _ => rfl
  eps_eps := fun _ => rfl
  even_comm := fun a b _ => Int.mul_comm a b
  d_add := fun _ _ => rfl
  d_d := fun _ => rfl
  d_leibniz := fun _ _ => by simp
  eps_d := fun _ => rfl
  iota_add := fun _ _ => rfl
  iota_iota := fun _ => rfl
  iota_leibniz := fun _ _ => by simp
  eps_iota := fun _ => rfl

private lemma part4 :
    (∀ (A : GDGA),
      (∀ a : A.Carrier, A.iota a = A.zero) →
      (∀ a : A.Carrier, A.d a ≠ A.one) →
      (¬ ∃ θ : A.Carrier, IsConnection A θ) ∧
      IsInvPoly A (uPoly A) ∧
      IsCartanCocycle A (uPoly A) ∧
      ∀ (w : A.Carrier) (q : Poly A),
        IsBasic A w → IsInvPoly A q →
        ¬ (∀ m : Nat, (uPoly A).coeff m =
            A.add ((cartanIncl A w).coeff m) ((cartanDiff A q).coeff m))) ∧
    (∃ A : GDGA, (∀ a : A.Carrier, A.iota a = A.zero) ∧ (∀ a : A.Carrier, A.d a ≠ A.one)) := by
  refine ⟨?_, ?_⟩
  · intro A hiota hdne
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨θ, _, hi1, _⟩
      have h01 : A.zero = A.one := (hiota θ).symm.trans hi1
      exact hdne A.zero ((d_zero_A A).trans h01)
    · intro k
      unfold IsInv lie
      rw [hiota, hiota, d_zero_A, A.zero_add]
    · intro k
      simp only [cartanDiff, uPoly]
      by_cases hk0 : k = 0
      · subst hk0; simp [d_zero_A]
      · rw [if_neg hk0, hiota]
        unfold gsub; rw [neg_zero_A, add_zero_A]
        split_ifs
        · exact d_one_A A
        · exact d_zero_A A
    · intro w q _ _ heq
      have h1 := heq 1
      simp [uPoly, cartanIncl, cartanDiff] at h1
      rw [hiota] at h1
      unfold gsub at h1
      rw [neg_zero_A, add_zero_A, A.zero_add] at h1
      exact hdne (q.coeff 1) h1.symm
  · refine ⟨pointGDGA, fun _ => rfl, ?_⟩
    intro a h
    simp [pointGDGA] at h

end OMA.S_mo_99687

theorem OMA.solution : type_of% @OMA.S_mo_99687.main :=
  ⟨OMA.S_mo_99687.part1,
   OMA.S_mo_99687.part2,
   OMA.S_mo_99687.part3,
   OMA.S_mo_99687.part4⟩
