import OMAStatements.S_mo_380841

open OMA.S_mo_380841

private lemma intSum_congr {g1 g2 : Nat → Int} :
    ∀ n : Nat, (∀ i, i < n → g1 i = g2 i) → intSum g1 n = intSum g2 n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [intSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private lemma intSum_add (g1 g2 : Nat → Int) :
    ∀ n : Nat, intSum (fun i => g1 i + g2 i) n = intSum g1 n + intSum g2 n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, ih]
    omega

private lemma intSum_mul_right (g : Nat → Int) (c : Int) :
    ∀ n : Nat, intSum (fun i => g i * c) n = intSum g n * c := by
  intro n
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih, Int.add_mul]

private lemma intSum_mul_left (c : Int) (g : Nat → Int) :
    ∀ n : Nat, intSum (fun i => c * g i) n = c * intSum g n := by
  intro n
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih, Int.mul_add]

private lemma intSum_succ_shift (g : Nat → Int) :
    ∀ n : Nat, intSum g (n + 1) = g 0 + intSum (fun i => g (i + 1)) n := by
  intro n
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    rw [intSum, ih, intSum]
    omega

private lemma intSum_reverse (g : Nat → Int) :
    ∀ n : Nat, intSum (fun i => g (n - i)) (n + 1) = intSum g (n + 1) := by
  intro n
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    rw [intSum_succ_shift (fun i => g (n + 1 - i)) (n + 1)]
    have h0 : n + 1 - 0 = n + 1 := by omega
    rw [h0]
    have hshift : intSum (fun i => g (n + 1 - (i + 1))) (n + 1) =
        intSum (fun i => g (n - i)) (n + 1) := by
      apply intSum_congr
      intro i _
      have : n + 1 - (i + 1) = n - i := by omega
      rw [this]
    rw [hshift, ih]
    simp only [intSum]
    omega

private lemma intSum_triangle_swap (a : Nat → Nat → Int) :
    ∀ d : Nat,
      intSum (fun k => intSum (fun i => a i k) (k + 1)) (d + 1) =
      intSum (fun i => intSum (fun r => a i (i + r)) (d - i + 1)) (d + 1) := by
  intro d
  induction d with
  | zero =>
    simp [intSum]
  | succ d ih =>
    rw [intSum, ih]
    have hstep :
        intSum (fun i => intSum (fun r => a i (i + r)) (d + 1 - i + 1)) (d + 1) =
        intSum (fun i => intSum (fun r => a i (i + r)) (d - i + 1)) (d + 1) +
        intSum (fun i => a i (d + 1)) (d + 1) := by
      rw [← intSum_add]
      apply intSum_congr
      intro i hi
      have h1 : d + 1 - i + 1 = (d - i + 1) + 1 := by omega
      have h2 : i + (d - i + 1) = d + 1 := by omega
      rw [h1, intSum, h2]
    have hlast : intSum (fun r => a (d + 1) (d + 1 + r)) (d + 1 - (d + 1) + 1) = a (d + 1) (d + 1) := by
      have : d + 1 - (d + 1) + 1 = 1 := by omega
      rw [this]
      simp [intSum]
    have hrhs : intSum (fun i => intSum (fun r => a i (i + r)) (d + 1 - i + 1)) (d + 1 + 1) =
        intSum (fun i => intSum (fun r => a i (i + r)) (d + 1 - i + 1)) (d + 1) +
        intSum (fun r => a (d + 1) (d + 1 + r)) (d + 1 - (d + 1) + 1) := rfl
    have hlhs : intSum (fun i => a i (d + 1)) (d + 1 + 1) =
        intSum (fun i => a i (d + 1)) (d + 1) + a (d + 1) (d + 1) := rfl
    rw [hrhs, hstep, hlast, hlhs]
    omega

private lemma altOne_succ (k : Nat) : altOne (k + 1) = -altOne k := by
  unfold altOne
  split <;> split <;> omega

private lemma binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [binom, ih k (by omega), ih (k + 1) (by omega)]

private lemma binom_self : ∀ n : Nat, binom n n = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, ih, binom_eq_zero_of_lt n (n + 1) (by omega)]

private lemma binom_symm : ∀ n k : Nat, k ≤ n → binom n (n - k) = binom n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp [binom, binom_self]
    | succ k =>
      by_cases hkn : k = n
      · rw [hkn]
        have : n + 1 - (n + 1) = 0 := by omega
        rw [this]
        simp [binom, binom_self, binom_eq_zero_of_lt n (n + 1) (by omega)]
      · have h1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [h1, binom, binom]
        have h2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [← h2, ih (k + 1) (by omega), ih k (by omega)]
        omega

private lemma binom_mul_binom :
    ∀ d k i : Nat, i ≤ k → k ≤ d →
      binom d i * binom (d - i) (k - i) = binom d k * binom k i := by
  intro d
  induction d with
  | zero =>
    intro k i hik hkd
    have hk : k = 0 := by omega
    have hi : i = 0 := by omega
    subst hk; subst hi; rfl
  | succ d ih =>
    intro k i hik hkd
    cases k with
    | zero =>
      have hi : i = 0 := by omega
      subst hi; simp [binom]
    | succ k =>
      cases i with
      | zero =>
        simp [binom]
      | succ i =>
        by_cases hkd' : k = d
        · rw [hkd']
          have h1 : d + 1 - (i + 1) = d - i := by omega
          rw [h1, binom_self, Nat.mul_one, binom_self, Nat.one_mul]
        · have hsub1 : d + 1 - (i + 1) = d - i := by omega
          have hsub2 : k + 1 - (i + 1) = k - i := by omega
          rw [hsub1, hsub2]
          simp only [binom]
          rw [Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.add_mul]
          have e1 := ih k i (by omega) (by omega)
          have e2 : binom d (i + 1) * binom (d - (i + 1)) (k - i) = binom d (k + 1) * binom (k + 1) (i + 1) := by
            have := ih (k + 1) (i + 1) (by omega) (by omega)
            have h3 : k + 1 - (i + 1) = k - i := by omega
            rwa [h3] at this
          by_cases hik' : i = k
          · subst hik'
            have h0 : i - i = 0 := by omega
            rw [h0, binom, binom_self]
            have hz : binom i (i + 1) = 0 := binom_eq_zero_of_lt i (i + 1) (by omega)
            rw [hz]
            simp
          · have hki : k - i = (k - i - 1) + 1 := by omega
            have hdi : d - i = (d - (i + 1)) + 1 := by omega
            have hpas : binom (d - i) (k - i) =
                binom (d - (i + 1)) (k - i - 1) + binom (d - (i + 1)) (k - i) := by
              rw [hdi, hki, binom]
              have : k - i - 1 + 1 = k - i := by omega
              rw [this]
            have e3 : binom d (i + 1) * binom (d - (i + 1)) (k - i - 1) = binom d k * binom k (i + 1) := by
              have := ih k (i + 1) (by omega) (by omega)
              have h3 : k - (i + 1) = k - i - 1 := by omega
              rwa [h3] at this
            rw [e1, hpas, Nat.mul_add, e3, e2]
            have hpas2 : binom (k + 1) (i + 1) = binom k i + binom k (i + 1) := rfl
            rw [hpas2, Nat.mul_add]
            omega

private lemma binom_theorem (t : Int) :
    ∀ m : Nat,
      intSum (fun j => altOne (m - j) * (binom m j : Int) * intPow t j) (m + 1) =
      intPow (t - 1) m := by
  intro m
  induction m with
  | zero =>
    simp [intSum, altOne, binom, intPow]
  | succ m ih =>
    have hsplit : intPow (t - 1) (m + 1) = intPow (t - 1) m * t - intPow (t - 1) m := by
      simp only [intPow, Int.mul_sub, Int.mul_one]
    rw [hsplit, ← ih]
    rw [← intSum_mul_right]
    -- Expand LHS by splitting j = 0 and j = j' + 1
    rw [intSum_succ_shift _ (m + 1)]
    have h0 : altOne (m + 1 - 0) * (binom (m + 1) 0 : Int) * intPow t 0 = -altOne m := by
      simp only [Nat.sub_zero, altOne_succ, binom, intPow, Int.mul_one]
      have : ((1 : Nat) : Int) = 1 := rfl
      rw [this, Int.mul_one]
    rw [h0]
    have hrest :
        intSum (fun j => altOne (m + 1 - (j + 1)) * (binom (m + 1) (j + 1) : Int) * intPow t (j + 1)) (m + 1) =
        intSum (fun j => altOne (m - j) * (binom m j : Int) * intPow t j * t) (m + 1) +
        intSum (fun j => altOne (m - j) * (binom m (j + 1) : Int) * intPow t (j + 1)) (m + 1) := by
      rw [← intSum_add]
      apply intSum_congr
      intro j _
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub, binom, intPow]
      have hcast : ((binom m j + binom m (j + 1) : Nat) : Int) =
          (binom m j : Int) + (binom m (j + 1) : Int) := by omega
      rw [hcast, Int.mul_add, Int.add_mul]
      congr 1
      ac_rfl
    rw [hrest]
    -- Now show: -altOne m + intSum (fun j => altOne (m - j) * binom m (j + 1) * t^(j+1)) (m + 1)
    -- = - intSum (fun j => altOne (m - j) * binom m j * t^j) (m + 1)
    have hneg :
        intSum (fun j => altOne (m - j) * (binom m (j + 1) : Int) * intPow t (j + 1)) (m + 1) =
        intSum (fun j => -(altOne (m - (j + 1)) * (binom m (j + 1) : Int) * intPow t (j + 1))) m := by
      rw [intSum]
      have hlast : binom m (m + 1) = 0 := binom_eq_zero_of_lt m (m + 1) (by omega)
      simp only [hlast, Int.ofNat_zero, Int.mul_zero, Int.zero_mul, Int.add_zero]
      apply intSum_congr
      intro j hj
      have hsub : m - j = (m - (j + 1)) + 1 := by omega
      rw [hsub, altOne_succ]
      rw [Int.neg_mul, Int.neg_mul]
    rw [hneg]
    have hsum_neg : ∀ (g : Nat → Int) (n : Nat), intSum (fun j => -(g j)) n = -(intSum g n) := by
      intro g n
      induction n with
      | zero => simp [intSum]
      | succ n ihn => simp only [intSum, ihn]; omega
    rw [hsum_neg]
    rw [intSum_succ_shift (fun j => altOne (m - j) * (binom m j : Int) * intPow t j) m]
    have h0' : altOne (m - 0) * (binom m 0 : Int) * intPow t 0 = altOne m := by
      simp only [Nat.sub_zero, binom, intPow, Int.mul_one]
      have : ((1 : Nat) : Int) = 1 := rfl
      rw [this, Int.mul_one]
    rw [h0']
    omega

private lemma part2 :
    ∀ (d : Nat) (f : Nat → Int) (t : Int),
      simplicialHPoly d f t = simplicialFPoly d f t := by
  intro d f t
  unfold simplicialHPoly simplicialH simplicialFPoly
  have h1 :
      intSum (fun k => intSum (fun i => altOne (k - i) * (binom (d - i) (d - k) : Int) * f i) (k + 1) * intPow t (d - k)) (d + 1) =
      intSum (fun k => intSum (fun i => altOne (k - i) * (binom (d - i) (d - k) : Int) * f i * intPow t (d - k)) (k + 1)) (d + 1) := by
    apply intSum_congr
    intro k _
    rw [intSum_mul_right]
  rw [h1, intSum_triangle_swap]
  apply intSum_congr
  intro i hi
  have h2 :
      intSum (fun r => altOne (i + r - i) * (binom (d - i) (d - (i + r)) : Int) * f i * intPow t (d - (i + r))) (d - i + 1) =
      f i * intSum (fun r => altOne r * (binom (d - i) (d - i - r) : Int) * intPow t (d - i - r)) (d - i + 1) := by
    rw [← intSum_mul_left]
    apply intSum_congr
    intro r _
    have hs1 : i + r - i = r := by omega
    have hs2 : d - (i + r) = d - i - r := by omega
    rw [hs1, hs2]
    ac_rfl
  rw [h2]
  congr 1
  have hrev := intSum_reverse (fun j => altOne ((d - i) - j) * (binom (d - i) j : Int) * intPow t j) (d - i)
  rw [binom_theorem t (d - i)] at hrev
  rw [← hrev]
  apply intSum_congr
  intro r hr
  have hs : (d - i) - ((d - i) - r) = r := by omega
  rw [hs]

private lemma alt_binom_sum_eq (k : Nat) :
    intSum (fun i => altOne (k - i) * (binom k i : Int)) (k + 1) = if k = 0 then 1 else 0 := by
  have h := binom_theorem 1 k
  have hpow : ∀ n, intPow 1 n = 1 := by
    intro n; induction n with | zero => rfl | succ n ih => simp [intPow, ih]
  have h1 : intSum (fun j => altOne (k - j) * (binom k j : Int) * intPow 1 j) (k + 1) =
      intSum (fun i => altOne (k - i) * (binom k i : Int)) (k + 1) := by
    apply intSum_congr
    intro i _
    rw [hpow i, Int.mul_one]
  rw [h1] at h
  rw [h]
  cases k with
  | zero => rfl
  | succ k => simp [intPow]

private lemma simplicialH_binom_self (d k : Nat) (hk : k ≤ d) :
    simplicialH d (fun i => (binom d i : Int)) k = if k = 0 then 1 else 0 := by
  unfold simplicialH
  have h1 :
      intSum (fun i => altOne (k - i) * (binom (d - i) (d - k) : Int) * (binom d i : Int)) (k + 1) =
      (binom d k : Int) * intSum (fun i => altOne (k - i) * (binom k i : Int)) (k + 1) := by
    rw [← intSum_mul_left]
    apply intSum_congr
    intro i hi
    have hik : i ≤ k := by omega
    have hsym : binom (d - i) (d - k) = binom (d - i) (k - i) := by
      have := binom_symm (d - i) (k - i) (by omega)
      have hsub : d - i - (k - i) = d - k := by omega
      rw [hsub] at this
      exact this
    rw [hsym]
    have hmul := binom_mul_binom d k i hik hk
    have hmulI : (binom d i : Int) * (binom (d - i) (k - i) : Int) =
        (binom d k : Int) * (binom k i : Int) := by
      exact_mod_cast hmul
    calc
      altOne (k - i) * (binom (d - i) (k - i) : Int) * (binom d i : Int)
          = altOne (k - i) * ((binom d i : Int) * (binom (d - i) (k - i) : Int)) := by ac_rfl
      _ = altOne (k - i) * ((binom d k : Int) * (binom k i : Int)) := by rw [hmulI]
      _ = (binom d k : Int) * (altOne (k - i) * (binom k i : Int)) := by ac_rfl
  rw [h1, alt_binom_sum_eq k]
  cases k with
  | zero => simp [binom]
  | succ k => simp

private lemma part3 :
    ∀ (d k : Nat), k ≤ d →
      simplicialH d (fun i => (binom (d + 1) i : Int)) k = 1 := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    decide
  | succ d ih =>
    intro k hk
    cases k with
    | zero =>
      simp [simplicialH, intSum, altOne, binom, binom_self]
    | succ k =>
      unfold simplicialH
      rw [intSum_succ_shift _ (k + 1)]
      have h0 : altOne (k + 1 - 0) * (binom (d + 1 - 0) (d + 1 - (k + 1)) : Int) * (binom (d + 2) 0 : Int) =
          altOne (k + 1 - 0) * (binom (d + 1 - 0) (d + 1 - (k + 1)) : Int) * (binom (d + 1) 0 : Int) := by
        simp [binom]
      rw [h0]
      have hsplit :
          intSum (fun i => altOne (k + 1 - (i + 1)) * (binom (d + 1 - (i + 1)) (d + 1 - (k + 1)) : Int) * (binom (d + 2) (i + 1) : Int)) (k + 1) =
          intSum (fun i => altOne (k + 1 - (i + 1)) * (binom (d + 1 - (i + 1)) (d + 1 - (k + 1)) : Int) * (binom (d + 1) (i + 1) : Int)) (k + 1) +
          intSum (fun i => altOne (k - i) * (binom (d - i) (d - k) : Int) * (binom (d + 1) i : Int)) (k + 1) := by
        rw [← intSum_add]
        apply intSum_congr
        intro i _
        have hs1 : k + 1 - (i + 1) = k - i := by omega
        have hs2 : d + 1 - (i + 1) = d - i := by omega
        have hs3 : d + 1 - (k + 1) = d - k := by omega
        have hpas : (binom (d + 2) (i + 1) : Int) = (binom (d + 1) (i + 1) : Int) + (binom (d + 1) i : Int) := by
          simp only [binom]
          omega
        rw [hpas, Int.mul_add, hs1, hs2, hs3]
      rw [hsplit]
      have hfirst :
          altOne (k + 1 - 0) * (binom (d + 1 - 0) (d + 1 - (k + 1)) : Int) * (binom (d + 1) 0 : Int) +
          intSum (fun i => altOne (k + 1 - (i + 1)) * (binom (d + 1 - (i + 1)) (d + 1 - (k + 1)) : Int) * (binom (d + 1) (i + 1) : Int)) (k + 1) =
          simplicialH (d + 1) (fun i => (binom (d + 1) i : Int)) (k + 1) := by
        unfold simplicialH
        rw [intSum_succ_shift _ (k + 1)]
      have hsecond :
          intSum (fun i => altOne (k - i) * (binom (d - i) (d - k) : Int) * (binom (d + 1) i : Int)) (k + 1) =
          simplicialH d (fun i => (binom (d + 1) i : Int)) k := rfl
      have hzero : simplicialH (d + 1) (fun i => (binom (d + 1) i : Int)) (k + 1) = 0 := by
        rw [simplicialH_binom_self (d + 1) (k + 1) hk]
        rfl
      have hone : simplicialH d (fun i => (binom (d + 1) i : Int)) k = 1 := ih k (by omega)
      omega

theorem OMA.solution : type_of% @OMA.S_mo_380841.main := by
  refine ⟨?_, part2, part3, ?_⟩
  · -- Part 1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k H hHT p q
      by_cases hpq : p = q
      · exact H.pure_weight p q (by omega)
      · exact hHT p q hpq
    · intro n H1 H2 h1 h2 p q hpq
      simp only [hodgeAdd, h1 p q hpq, h2 p q hpq]
    · intro n H hHT p q hpq
      cases p with
      | zero => rfl
      | succ p' =>
        cases q with
        | zero => rfl
        | succ q' => exact hHT p' q' (by omega)
    · intro n H_IH H_rem H_smooth hadd hHT p q hpq
      have h1 := hadd p q
      have h2 := hHT p q hpq
      omega
    · intro k b
      refine ⟨?_, ?_⟩
      · intro p q hpq
        have hnot : ¬ (p = k ∧ q = k) := by omega
        simp [diagHodgeProfile, hnot]
      · simp [diagHodgeProfile]
  · -- Part 4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · intro t
      simp only [intSum, pyramidIH, intPow, Nat.sub_self]
      have h2 : (t - 1) * (t - 1) = t * t - 2 * t + 1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
      have h3 : (t - 1) * (t - 1) * (t - 1) = t * t * t - 3 * (t * t) + 3 * t - 1 := by
        rw [h2, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_one]
        have h1 : 2 * t * t = 2 * (t * t) := Int.mul_assoc 2 t t
        rw [h1]; omega
      have h1 : 1 * (t - 1) = t - 1 := Int.one_mul _
      have h5 : 5 * (1 * (t - 1) * (t - 1)) = 5 * (t * t) - 10 * t + 5 := by
        rw [h1, h2, Int.mul_add, Int.mul_sub]
        have : 5 * (2 * t) = 10 * t := by rw [← Int.mul_assoc]; rfl
        omega
      have h8 : 8 * (1 * (t - 1)) = 8 * t - 8 := by rw [h1, Int.mul_sub]; omega
      have h13 : 1 * (1 * (t - 1) * (t - 1) * (t - 1)) = t * t * t - 3 * (t * t) + 3 * t - 1 := by
        rw [h1, Int.one_mul, h3]
      rw [h13, h5, h8]
      simp only [Int.one_mul]
      omega
    · intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · intro t
      have h0 : simplicialH 3 octahedronF 0 = 1 := by decide
      have h1 : simplicialH 3 octahedronF 1 = 3 := by decide
      have h2 : simplicialH 3 octahedronF 2 = 3 := by decide
      have h3 : simplicialH 3 octahedronF 3 = 1 := by decide
      unfold simplicialHPoly
      simp only [intSum, h0, h1, h2, h3, pyramidIH, intPow, Nat.sub_self]
      rw [Int.mul_add, Int.mul_one]
      simp only [Int.one_mul]
      omega
    · intro k hk
      refine ⟨?_, ?_, ?_⟩
      · intro p q
        by_cases h : p = k ∧ q = k
        · simp only [diagHodgeProfile, if_pos h]
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> decide
        · simp [diagHodgeProfile, h]
      · intro p q hpq
        have hnot : ¬ (p = k ∧ q = k) := by omega
        simp [diagHodgeProfile, hnot]
      · intro p q hpq
        have hnot : ¬ (p = k ∧ q = k) := by omega
        simp [diagHodgeProfile, hnot]
