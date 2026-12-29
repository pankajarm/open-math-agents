import OMAStatements.S_oeis_a238879_c2

/-!
Proof outline. T vanishes when p + q is odd. Writing E(m,i) = T(2i,2m) and
O(m,i) = T(2i+1,2m+1), the rule gives E(m,i) = E(m,i-1) + E(m-1,i) and
O(m,i) = O(m,i-1) + E(m,i) + O(m-1,i), from which
(m+1) E(m,i) = (m+1-i) C(m+i,i) and O(m,i) = (m+1-i) C(m+i+1,i) for i <= m+1.
The even row 2m sums to E(m+1,m), and the odd row is summed by a closed form for
its partial sums.
-/

namespace OMA.P_oeis_a238879_c2

open OMA.S_oeis_a238879_c2 Finset

theorem T_gt {p q : ℕ} (h : q < p) : T p q = 0 := by
  rw [T, if_neg (by omega), if_pos h]

theorem T00 : T 0 0 = 1 := by
  rw [T]; simp

theorem T_step (p q : ℕ) (h0 : ¬(p = 0 ∧ q = 0)) (hpq : p ≤ q) :
    T p q = (if 2 ≤ p then T (p - 2) q else 0) +
      q % 2 * (if 1 ≤ p then T (p - 1) (q - 1) else 0) +
      (if 2 ≤ q then T p (q - 2) else 0) := by
  conv_lhs => rw [T]
  rw [if_neg h0, if_neg (by omega)]
  simp only [dite_eq_ite]

theorem T_step3 (p q : ℕ) (hp : 2 ≤ p) (hq : p ≤ q) :
    T p q = T (p - 2) q + q % 2 * T (p - 1) (q - 1) + T p (q - 2) := by
  rw [T_step p q (by omega) hq, if_pos hp, if_pos (by omega : 1 ≤ p),
    if_pos (by omega : 2 ≤ q)]

theorem T_step1 (q : ℕ) (hq : 3 ≤ q) :
    T 1 q = q % 2 * T 0 (q - 1) + T 1 (q - 2) := by
  rw [T_step 1 q (by omega) (by omega), if_neg (by omega : ¬ 2 ≤ 1),
    if_pos (by omega : 1 ≤ 1), if_pos (by omega : 2 ≤ q)]
  simp

theorem T_step0 (q : ℕ) (hq : 2 ≤ q) : T 0 q = T 0 (q - 2) := by
  rw [T_step 0 q (by omega) (by omega), if_neg (by omega : ¬ 2 ≤ 0),
    if_neg (by omega : ¬ 1 ≤ 0), if_pos hq]
  simp

theorem T11 : T 1 1 = 1 := by
  rw [T_step 1 1 (by omega) (by omega), if_neg (by omega : ¬ 2 ≤ 1),
    if_pos (by omega : 1 ≤ 1), if_neg (by omega : ¬ 2 ≤ 1)]
  simp [T00]

theorem T_odd : ∀ s p q : ℕ, p + q = s → (p + q) % 2 = 1 → T p q = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro p q hs hodd
    by_cases hq : q < p
    · exact T_gt hq
    rw [T_step p q (by omega) (by omega)]
    have h1 : (if 2 ≤ p then T (p - 2) q else 0) = 0 := by
      split_ifs with h
      · exact ih (p - 2 + q) (by omega) _ _ rfl (by omega)
      · rfl
    have h2 : q % 2 * (if 1 ≤ p then T (p - 1) (q - 1) else 0) = 0 := by
      split_ifs with h
      · rcases Nat.mod_two_eq_zero_or_one q with h' | h'
        · rw [h']; simp
        · rw [ih (p - 1 + (q - 1)) (by omega) _ _ rfl (by omega)]; simp
      · simp
    have h3 : (if 2 ≤ q then T p (q - 2) else 0) = 0 := by
      split_ifs with h
      · exact ih (p + (q - 2)) (by omega) _ _ rfl (by omega)
      · rfl
    rw [h1, h2, h3]

theorem E0 : ∀ m : ℕ, T 0 (2 * m) = 1 := by
  intro m
  induction m with
  | zero => exact T00
  | succ k ih =>
    rw [T_step0 (2 * (k + 1)) (by omega), show 2 * (k + 1) - 2 = 2 * k from by omega, ih]

theorem O0 : ∀ m : ℕ, T 1 (2 * m + 1) = m + 1 := by
  intro m
  induction m with
  | zero => exact T11
  | succ k ih =>
    rw [T_step1 (2 * (k + 1) + 1) (by omega),
      show (2 * (k + 1) + 1) % 2 = 1 from by omega,
      show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) from by omega,
      show 2 * (k + 1) + 1 - 2 = 2 * k + 1 from by omega, E0, ih]
    ring

theorem Erec (j m : ℕ) (h : j ≤ m) :
    T (2 * (j + 1)) (2 * (m + 1)) = T (2 * j) (2 * (m + 1)) + T (2 * (j + 1)) (2 * m) := by
  rw [T_step3 (2 * (j + 1)) (2 * (m + 1)) (by omega) (by omega),
    show 2 * (j + 1) - 2 = 2 * j from by omega,
    show (2 * (m + 1)) % 2 = 0 from by omega,
    show 2 * (m + 1) - 2 = 2 * m from by omega]
  simp

theorem Orec (j m : ℕ) (h : j ≤ m) :
    T (2 * (j + 1) + 1) (2 * (m + 1) + 1) = T (2 * j + 1) (2 * (m + 1) + 1)
      + T (2 * (j + 1)) (2 * (m + 1)) + T (2 * (j + 1) + 1) (2 * m + 1) := by
  rw [T_step3 (2 * (j + 1) + 1) (2 * (m + 1) + 1) (by omega) (by omega),
    show 2 * (j + 1) + 1 - 2 = 2 * j + 1 from by omega,
    show (2 * (m + 1) + 1) % 2 = 1 from by omega,
    show 2 * (j + 1) + 1 - 1 = 2 * (j + 1) from by omega,
    show 2 * (m + 1) + 1 - 1 = 2 * (m + 1) from by omega,
    show 2 * (m + 1) + 1 - 2 = 2 * m + 1 from by omega]
  simp

theorem pascal (n k : ℕ) :
    ((n + 1).choose (k + 1) : ℤ) = (n.choose k : ℤ) + (n.choose (k + 1) : ℤ) := by
  rw [Nat.choose_succ_succ']; push_cast; ring

theorem absorb (a k : ℕ) :
    ((a + k).choose (k + 1) : ℤ) * ((k : ℤ) + 1) = ((a + k).choose k : ℤ) * (a : ℤ) := by
  have h := Nat.choose_succ_right_eq (a + k) k
  rw [show a + k - k = a from by omega] at h
  exact_mod_cast h

theorem Ecl : ∀ m i : ℕ, i ≤ m + 1 →
    ((m : ℤ) + 1) * (T (2 * i) (2 * m) : ℤ) = ((m : ℤ) + 1 - i) * ((m + i).choose i : ℤ) := by
  intro m
  induction m with
  | zero =>
    intro i hi
    interval_cases i
    · simp [T00]
    · rw [T_gt (by omega : 2 * 0 < 2 * 1)]; simp
  | succ m ih =>
    intro i
    induction i with
    | zero => intro _; rw [show 2 * 0 = 0 from rfl, E0]; simp
    | succ j ihj =>
      intro hi
      by_cases hj : j = m + 1
      · subst hj
        rw [T_gt (by omega : 2 * (m + 1) < 2 * (m + 1 + 1))]
        push_cast; ring
      · have hjm : j ≤ m := by omega
        have A := ihj (by omega)
        have B := ih (j + 1) (by omega)
        have r : (T (2 * (j + 1)) (2 * (m + 1)) : ℤ)
            = (T (2 * j) (2 * (m + 1)) : ℤ) + (T (2 * (j + 1)) (2 * m) : ℤ) := by
          exact_mod_cast Erec j m hjm
        have P := pascal (m + 1 + j) j
        have Q := absorb (m + 1) j
        rw [show m + (j + 1) = m + 1 + j from by omega] at B
        rw [show m + 1 + (j + 1) = m + 1 + j + 1 from by omega, P, r]
        push_cast at A B Q ⊢
        have hm : ((m : ℤ) + 1) ≠ 0 := by positivity
        have key : ((m : ℤ) + 1) *
            (((m : ℤ) + 1 + 1) * ((T (2 * j) (2 * (m + 1)) : ℤ) + (T (2 * (j + 1)) (2 * m) : ℤ))
              - ((m : ℤ) + 1 + 1 - ((j : ℤ) + 1)) *
                (((m + 1 + j).choose j : ℤ) + ((m + 1 + j).choose (j + 1) : ℤ))) = 0 := by
          linear_combination ((m : ℤ) + 1) * A + ((m : ℤ) + 2) * B - Q
        exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hm)

theorem Ocl : ∀ m i : ℕ, i ≤ m + 1 →
    (T (2 * i + 1) (2 * m + 1) : ℤ) = ((m : ℤ) + 1 - i) * ((m + i + 1).choose i : ℤ) := by
  intro m
  induction m with
  | zero =>
    intro i hi
    interval_cases i
    · simp [T11]
    · rw [T_gt (by omega : 2 * 0 + 1 < 2 * 1 + 1)]; simp
  | succ m ih =>
    intro i
    induction i with
    | zero => intro _; rw [show 2 * 0 + 1 = 1 from rfl, O0]; simp
    | succ j ihj =>
      intro hi
      by_cases hj : j = m + 1
      · subst hj
        rw [T_gt (by omega : 2 * (m + 1) + 1 < 2 * (m + 1 + 1) + 1)]
        push_cast; ring
      · have hjm : j ≤ m := by omega
        have A := ihj (by omega)
        have B := ih (j + 1) (by omega)
        have C := Ecl (m + 1) (j + 1) (by omega)
        have r : (T (2 * (j + 1) + 1) (2 * (m + 1) + 1) : ℤ)
            = (T (2 * j + 1) (2 * (m + 1) + 1) : ℤ) + (T (2 * (j + 1)) (2 * (m + 1)) : ℤ)
              + (T (2 * (j + 1) + 1) (2 * m + 1) : ℤ) := by
          exact_mod_cast Orec j m hjm
        have P := pascal (m + 2 + j) j
        have Q := absorb (m + 2) j
        rw [show m + 1 + j + 1 = m + 2 + j from by omega] at A
        rw [show m + (j + 1) + 1 = m + 2 + j from by omega] at B
        rw [show m + 1 + (j + 1) = m + 2 + j from by omega] at C
        rw [show m + 1 + (j + 1) + 1 = m + 2 + j + 1 from by omega, P, r]
        push_cast at A B C Q ⊢
        have hm : ((m : ℤ) + 2) ≠ 0 := by positivity
        have key : ((m : ℤ) + 2) *
            ((T (2 * j + 1) (2 * (m + 1) + 1) : ℤ) + (T (2 * (j + 1)) (2 * (m + 1)) : ℤ)
              + (T (2 * (j + 1) + 1) (2 * m + 1) : ℤ)
              - ((m : ℤ) + 1 + 1 - ((j : ℤ) + 1)) *
                (((m + 2 + j).choose j : ℤ) + ((m + 2 + j).choose (j + 1) : ℤ))) = 0 := by
          linear_combination ((m : ℤ) + 2) * A + C + ((m : ℤ) + 2) * B - Q
        exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hm)

theorem sum_pairs (f : ℕ → ℕ) (k : ℕ) :
    ∑ p ∈ range (2 * k), f p = ∑ i ∈ range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 from by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

theorem Ehock (m : ℕ) : ∀ k : ℕ, k ≤ m →
    T (2 * k) (2 * (m + 1)) = ∑ i ∈ range (k + 1), T (2 * i) (2 * m) := by
  intro k
  induction k with
  | zero => intro _; simp [E0]
  | succ k ih =>
    intro hk
    rw [Erec k m (by omega), ih (by omega), sum_range_succ _ (k + 1)]

theorem even_row (m : ℕ) : a (2 * m) = T (2 * m) (2 * (m + 1)) := by
  unfold a
  rw [sum_range_succ, sum_pairs, Ehock m m le_rfl, sum_range_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [T_odd _ (2 * i + 1) (2 * m) rfl (by omega)]
  rfl

theorem odd_row (m : ℕ) : a (2 * m + 1) = ∑ i ∈ range (m + 1), T (2 * i + 1) (2 * m + 1) := by
  unfold a
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) from by ring, sum_pairs]
  apply sum_congr rfl
  intro i _
  rw [T_odd _ (2 * i) (2 * m + 1) rfl (by omega)]
  simp

theorem Osum (m : ℕ) : ∀ k : ℕ,
    ((m : ℤ) + 3) * ∑ i ∈ range (k + 1), ((m : ℤ) + 1 - i) * ((m + i + 1).choose i : ℤ)
      = (((m : ℤ) + 1) * ((m : ℤ) + 3) - ((m : ℤ) + 2) * k) * ((m + 2 + k).choose k : ℤ) := by
  intro k
  induction k with
  | zero => simp; ring
  | succ k ih =>
    have P := pascal (m + 2 + k) k
    have Q := absorb (m + 2) k
    rw [sum_range_succ, mul_add, ih,
      show m + (k + 1) + 1 = m + 2 + k from by omega,
      show m + 2 + (k + 1) = m + 2 + k + 1 from by omega, P]
    push_cast at Q ⊢
    linear_combination (-1 : ℤ) * Q

theorem main' : (∀ n : ℕ, a (2 * n) = catalan (n + 1)) ∧
    (∀ n : ℕ, a (2 * n + 1) = A002054 (n + 1)) := by
  constructor
  · intro m
    rw [even_row]
    have C := Ecl (m + 1) m (by omega)
    have h1 := succ_mul_catalan_eq_centralBinom (m + 1)
    have h2 : Nat.centralBinom (m + 1) = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom, show 2 * (m + 1) = 2 * m + 1 + 1 from by ring,
        Nat.choose_succ_succ', Nat.choose_symm_half]
      ring
    rw [show m + 1 + m = 2 * m + 1 from by omega] at C
    have h3 : ((m : ℤ) + 2) * (catalan (m + 1) : ℤ) = 2 * ((2 * m + 1).choose m : ℤ) := by
      rw [h2] at h1
      exact_mod_cast h1
    push_cast at C
    have hm : ((m : ℤ) + 2) ≠ 0 := by positivity
    have key : ((m : ℤ) + 2) * ((T (2 * m) (2 * (m + 1)) : ℤ) - (catalan (m + 1) : ℤ)) = 0 := by
      linear_combination C - h3
    have := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hm)
    exact_mod_cast this
  · intro m
    rw [odd_row]
    have S := Osum m m
    have h1 := Nat.choose_mul_succ_eq (2 * m + 2) m
    rw [show 2 * m + 2 + 1 - m = m + 3 from by omega] at h1
    have h1' : ((2 * m + 2).choose m : ℤ) * (2 * (m : ℤ) + 3)
        = ((2 * m + 3).choose m : ℤ) * ((m : ℤ) + 3) := by
      exact_mod_cast h1
    have e : (∑ i ∈ range (m + 1), T (2 * i + 1) (2 * m + 1) : ℕ)
        = (∑ i ∈ range (m + 1), ((m : ℤ) + 1 - i) * ((m + i + 1).choose i : ℤ)) := by
      push_cast
      apply sum_congr rfl
      intro i hi
      exact Ocl m i (by have := mem_range.mp hi; omega)
    rw [← e, show m + 2 + m = 2 * m + 2 from by omega] at S
    have hm : ((m : ℤ) + 3) ≠ 0 := by positivity
    have key : ((m : ℤ) + 3) *
        (((∑ i ∈ range (m + 1), T (2 * i + 1) (2 * m + 1) : ℕ) : ℤ)
          - ((2 * m + 3).choose m : ℤ)) = 0 := by
      linear_combination S + h1'
    have := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hm)
    unfold A002054
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 from by ring, show m + 1 - 1 = m from by omega]
    exact_mod_cast this

end OMA.P_oeis_a238879_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a238879_c2.main := OMA.P_oeis_a238879_c2.main'
