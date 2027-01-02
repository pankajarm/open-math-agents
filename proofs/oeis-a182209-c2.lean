import OMAStatements.S_oeis_a182209_c2

/-!
Proof of OMA.S_oeis_a182209_c2.main.
Credit: @pankajarm (corrected edition oeis-a182209-c2).
The mod-32 Hamming block lemmas (`cut`, `same`, `failure`, `nearby`, `classify`) and `S 3` proof
are adapted from `proofs/oeis-a182209.lean` on upstream main by @science-prince (PR 283205),
building on @ANaka (site receipt 52076) and @ishaanko (statement PR 56702, first proof PR 62674).
-/

namespace OMA.P_oeis_a182209_c2

open OMA.S_oeis_a182209_c2 Nat

private lemma step (m n : ℕ) : D m n = (m + n) % 2 + D (m / 2) (n / 2) := by
  unfold D
  rw [← Nat.xor_mod_two_eq, ← Nat.xor_div_two]
  rcases Nat.eq_zero_or_pos (m ^^^ n) with h | h
  · simp [h]
  · rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

private lemma D_eq_zero_iff (m n : ℕ) : D m n = 0 ↔ m = n := by
  constructor
  · intro h
    by_contra hne
    exact Nat.getLast_digit_ne_zero 2 (Nat.xor_eq_zero_iff.not.2 hne)
      (List.sum_eq_zero_iff.1 h _ (List.getLast_mem _))
  · rintro rfl
    simp [D]

private lemma D_double_double (m n : ℕ) : D (2 * m) (2 * n) = D m n := by
  rw [step]
  simp [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

private lemma D_odd_odd (m n : ℕ) : D (2 * m + 1) (2 * n + 1) = D m n := by
  rw [step]
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2]
  omega

private lemma D_odd_even (m n : ℕ) : D (2 * m + 1) (2 * n) = 1 + D m n := by
  rw [step]
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * n) / 2 = n := by omega
  rw [h1, h2]
  omega

private lemma D_even_odd (m n : ℕ) : D (2 * m) (2 * n + 1) = 1 + D m n := by
  rw [step]
  have h1 : (2 * m) / 2 = m := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2]
  omega

private lemma cut_pow (k x y : ℕ) :
    D x y = D (x % 2 ^ k) (y % 2 ^ k) + D (x / 2 ^ k) (y / 2 ^ k) := by
  let w (z : ℕ) := (digits 2 z).sum
  have hstep (z : ℕ) : w z = z % 2 + w (z / 2) := by
    rcases Nat.eq_zero_or_pos z with rfl | h
    · rfl
    simp only [w, digits_def' one_lt_two h, List.sum_cons]
  have split (z j : ℕ) : w z = w (z % 2 ^ j) + w (z / 2 ^ j) := by
    induction j generalizing z with
    | zero => simp [w, Nat.mod_one]
    | succ j ih =>
      rw [Nat.pow_succ', hstep z, hstep (z % _), mod_mul_right_mod, mod_mul_right_div_self,
        ← Nat.div_div_eq_div_mul, ih (z / 2), add_assoc]
  simpa only [D, w, xor_mod_two_pow, xor_div_two_pow] using split (x ^^^ y) k

private lemma cut (x y : ℕ) :
    D x y = D (x % 32) (y % 32) + D (x / 32) (y / 32) :=
  cut_pow 5 x y

private lemma same {x y : ℕ} (h : x / 32 = y / 32) :
    D x y = D (x % 32) (y % 32) := by
  rw [cut, h]; simp [D]

private lemma same8 {x y : ℕ} (h : x / 8 = y / 8) :
    D x y = D (x % 8) (y % 8) := by
  have hc := cut_pow 3 x y
  rw [show (2 : ℕ) ^ 3 = 8 by norm_num, h] at hc
  rw [hc]; simp [D]

private lemma same16 {x y : ℕ} (h : x / 16 = y / 16) :
    D x y = D (x % 16) (y % 16) := by
  have hc := cut_pow 4 x y
  rw [show (2 : ℕ) ^ 4 = 16 by norm_num, h] at hc
  rw [hc]; simp [D]

private lemma failure (n : ℕ) (hc : 1 < n % 32) : ∃ m < n,
    n ≤ m + 4 ∧ 2 ≤ D m n ∧ D m n ≤ 3 ∧ ∀ s < n, m < s → D m s ≠ D m n := by
  have bad : ∀ c < 32, 1 < c → ∃ r < c,
      c ≤ r + 4 ∧ 2 ≤ D r c ∧ D r c ≤ 3 ∧ ∀ s < c, r < s → D r s ≠ D r c := by decide +kernel
  obtain ⟨r, hr, h4, hd, hu, stop⟩ := bad _ (mod_lt n (by decide)) hc
  let m := n - n % 32 + r
  have e : m % 32 = r := by omega
  refine ⟨m, by omega, by omega, ?_⟩
  rw [same (x := m) (y := n) (by omega), e]
  refine ⟨hd, hu, fun s hs h => ?_⟩
  rw [same (x := m) (y := s) (by omega), e]
  exact stop _ (by omega) (by omega)

private lemma nearby {n m : ℕ} (hc : n % 32 ≤ 1) (hm : m < n)
    (hd : 2 ≤ D m n) (hu : D m n ≤ 3) :
    ∃ j : Fin 8, 0 < j.val ∧ m + j.val < n ∧ D m (m + j.val) = D m n := by
  have q : m / 32 < n / 32 := by
    by_contra! he
    rw [same (x := m) (y := n) (by omega)] at hd
    have small : ∀ i < 2, ∀ k < 2, D i k ≤ 1 := by decide
    have := small (m % 32) (by omega) (n % 32) (by omega)
    omega
  have lt : D (m % 32) (n % 32) < D m n := by
    rw [cut m n, lt_add_iff_pos_right]
    exact List.sum_pos_iff_exists_pos_nat.mpr
      ⟨_, List.getLast_mem _, pos_of_ne_zero (getLast_digit_ne_zero 2 (Nat.xor_ne_zero_iff.2 q.ne))⟩
  have jump : ∀ (r : Fin 32) (c : Fin 2) (d : Fin 4), 2 ≤ d.val → D r c < d.val →
      ∃ j : Fin 8, 0 < j.val ∧ r.val + j.val < 32 ∧ D r (r.val + j.val) = d.val := by
    decide +kernel
  obtain ⟨j, hj, bound, eq⟩ := jump ⟨m % 32, by omega⟩ ⟨n % 32, by omega⟩
    ⟨D m n, by omega⟩ hd lt
  change m % 32 + j.val < 32 at bound
  refine ⟨j, hj, by omega, ?_⟩
  rw [same (x := m) (y := m + j.val) (by omega),
    show (m + j.val) % 32 = m % 32 + j.val by omega]
  exact eq

private lemma classify (n : ℕ) : S 3 n ↔ n % 32 ≤ 1 := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨m, hm, _, hd, hu, stop⟩ := failure n hc
    obtain ⟨s, hs, hsn, e⟩ := h m hm hd hu
    exact stop s hsn hs e
  · intro hc m hm hd hu
    obtain ⟨j, hj, lt, eq⟩ := nearby hc hm hd hu
    exact ⟨_, by omega, lt, eq⟩

private lemma parent_main :
    ∀ n : ℕ, Odd n → 3 < n → (S 3 n ↔ ∃ t : ℕ, n = 2 ^ (2 * 3 - 1) * t + 1) := by
  rintro n ⟨u, hu⟩ _
  rw [classify]
  exact ⟨fun _ => ⟨n / 32, by omega⟩, by rintro ⟨t, rfl⟩; omega⟩

private lemma padicValNat_two_even {k : ℕ} (hk : k ≠ 0) :
    padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by norm_num) hk, padicValNat.self (by norm_num), add_comm]

private lemma padicValNat_two_odd {k : ℕ} (hk : k % 2 = 1) :
    padicValNat 2 k = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  omega

private lemma D_eq_one_ge (n : ℕ) :
    ∀ m, n < m → D n m = 1 → n + 2 ^ padicValNat 2 (n + 1) ≤ m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hlt hD
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [padicValNat_two_odd (by omega), pow_zero]
      omega
    · have hv : padicValNat 2 (2 * k + 1 + 1) = padicValNat 2 (k + 1) + 1 := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
        exact padicValNat_two_even (by omega)
      rw [hv, pow_succ']
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · rw [D_odd_even] at hD
        have hkj : k = j := (D_eq_zero_iff k j).mp (by omega)
        omega
      · rw [D_odd_odd] at hD
        have hsub := ih k (by omega) j (by omega) hD
        omega

private lemma plus2_odd_spec (n : ℕ) (hn : n % 2 = 1) :
    D n (n + 2 ^ (padicValNat 2 (n + 1) - 1)) = 2 ∧
      ∀ m, n ≤ m → D n m = 2 → n + 2 ^ (padicValNat 2 (n + 1) - 1) ≤ m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hv : padicValNat 2 (2 * k + 1 + 1) = padicValNat 2 (k + 1) + 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      exact padicValNat_two_even (by omega)
    rw [hv, Nat.add_sub_cancel]
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · rw [padicValNat_two_odd (by omega), pow_zero]
      constructor
      · rw [show 2 * (2 * q) + 1 + 1 = 2 * (2 * q + 1) by omega, D_odd_even,
          D_even_odd, (D_eq_zero_iff q q).mpr rfl]
      · intro m hm hD
        by_contra hlt
        have heq : m = 2 * (2 * q) + 1 := by omega
        subst heq
        rw [(D_eq_zero_iff _ _).mpr rfl] at hD
        omega
    · have hv' : 1 ≤ padicValNat 2 (2 * q + 1 + 1) := by
        rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, padicValNat_two_even (by omega)]
        omega
      have hpow : 2 ^ padicValNat 2 (2 * q + 1 + 1) =
          2 * 2 ^ (padicValNat 2 (2 * q + 1 + 1) - 1) := by
        conv_lhs => rw [show padicValNat 2 (2 * q + 1 + 1) =
          (padicValNat 2 (2 * q + 1 + 1) - 1) + 1 by omega, pow_succ']
      obtain ⟨hwit, hmin⟩ := ih (2 * q + 1) (by omega) (by omega)
      constructor
      · rw [hpow, show 2 * (2 * q + 1) + 1 + 2 * 2 ^ (padicValNat 2 (2 * q + 1 + 1) - 1) =
          2 * ((2 * q + 1) + 2 ^ (padicValNat 2 (2 * q + 1 + 1) - 1)) + 1 by omega, D_odd_odd]
        exact hwit
      · intro m hm hD
        rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
        · rw [D_odd_even] at hD
          have hgt : 2 * q + 1 < j := by omega
          have h1 := D_eq_one_ge (2 * q + 1) j hgt (by omega)
          omega
        · rw [D_odd_odd] at hD
          have hle := hmin j (by omega) hD
          omega

private lemma plus2_mod4_two_spec (n : ℕ) (hn : n % 4 = 2) :
    D n (n + 2 ^ (padicValNat 2 (n + 2) - 1)) = 2 ∧
      ∀ m, n ≤ m → D n m = 2 → n + 2 ^ (padicValNat 2 (n + 2) - 1) ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  have hk_odd : k % 2 = 1 := by omega
  have hv : padicValNat 2 (2 * k + 2) = padicValNat 2 (k + 1) + 1 := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega]
    exact padicValNat_two_even (by omega)
  have hv1 : 1 ≤ padicValNat 2 (k + 1) := by
    obtain ⟨q, hq⟩ : ∃ q, k + 1 = 2 * (q + 1) := ⟨(k - 1) / 2, by omega⟩
    rw [hq, padicValNat_two_even (by omega)]
    omega
  have hpow : 2 ^ (padicValNat 2 (2 * k + 2) - 1) = 2 * 2 ^ (padicValNat 2 (k + 1) - 1) := by
    rw [hv, Nat.add_sub_cancel]
    conv_lhs => rw [show padicValNat 2 (k + 1) = (padicValNat 2 (k + 1) - 1) + 1 by omega,
      pow_succ']
  obtain ⟨hwit, hmin⟩ := plus2_odd_spec k hk_odd
  constructor
  · rw [hpow, show 2 * k + 2 * 2 ^ (padicValNat 2 (k + 1) - 1) =
      2 * (k + 2 ^ (padicValNat 2 (k + 1) - 1)) by omega, D_double_double]
    exact hwit
  · intro m hm hD
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [D_double_double] at hD
      have hle := hmin j (by omega) hD
      omega
    · rw [D_even_odd] at hD
      have hlt : k < j := by
        by_contra hle
        have heq : k = j := by omega
        subst heq
        rw [(D_eq_zero_iff k k).mpr rfl] at hD
        omega
      have h1 := D_eq_one_ge k j hlt (by omega)
      have hpow2 : 2 ^ padicValNat 2 (k + 1) = 2 * 2 ^ (padicValNat 2 (k + 1) - 1) := by
        conv_lhs => rw [show padicValNat 2 (k + 1) = (padicValNat 2 (k + 1) - 1) + 1 by omega,
          pow_succ']
      omega

private lemma plus2_mod4_zero_spec (n : ℕ) (hn : n % 4 = 0) :
    D n (n + 3) = 2 ∧ ∀ m, n ≤ m → D n m = 2 → n + 3 ≤ m := by
  have hdec : ∀ r < 8, r % 4 = 0 → D r (r + 3) = 2 ∧ ∀ c, r ≤ c → c < r + 3 → D r c ≠ 2 := by
    decide
  obtain ⟨hD, hno⟩ := hdec (n % 8) (by omega) (by omega)
  constructor
  · rw [same8 (x := n) (y := n + 3) (by omega), show (n + 3) % 8 = n % 8 + 3 by omega]
    exact hD
  · intro m hm hDm
    by_contra hlt
    rw [same8 (x := n) (y := m) (by omega)] at hDm
    exact hno (m % 8) (by omega) (by omega) hDm

private lemma plus2_eq_of_spec {n m0 : ℕ} (hle : n ≤ m0) (hD : D n m0 = 2)
    (hmin : ∀ m, n ≤ m → D n m = 2 → m0 ≤ m) : plus2 n = m0 := by
  unfold plus2
  apply le_antisymm
  · exact Nat.sInf_le ⟨hle, hD⟩
  · exact le_csInf ⟨m0, hle, hD⟩ fun m hm => hmin m hm.1 hm.2

private lemma plus2_spec (n : ℕ) :
    n ≤ plus2 n ∧ D n (plus2 n) = 2 ∧ ∀ m : ℕ, n ≤ m → D n m = 2 → plus2 n ≤ m := by
  have hmod : n % 2 = 1 ∨ n % 4 = 2 ∨ n % 4 = 0 := by omega
  rcases hmod with h | h | h
  · obtain ⟨hD, hmin⟩ := plus2_odd_spec n h
    rw [plus2_eq_of_spec (Nat.le_add_right _ _) hD hmin]
    exact ⟨Nat.le_add_right _ _, hD, hmin⟩
  · obtain ⟨hD, hmin⟩ := plus2_mod4_two_spec n h
    rw [plus2_eq_of_spec (Nat.le_add_right _ _) hD hmin]
    exact ⟨Nat.le_add_right _ _, hD, hmin⟩
  · obtain ⟨hD, hmin⟩ := plus2_mod4_zero_spec n h
    rw [plus2_eq_of_spec (Nat.le_add_right _ _) hD hmin]
    exact ⟨Nat.le_add_right _ _, hD, hmin⟩

private lemma a_eq_of_spec {n m0 : ℕ} (hle : n ≤ m0) (hD : D n m0 = 3)
    (hmin : ∀ m, n ≤ m → D n m = 3 → m0 ≤ m) : a n = m0 := by
  unfold a
  apply le_antisymm
  · exact Nat.sInf_le ⟨hle, hD⟩
  · exact le_csInf ⟨m0, hle, hD⟩ fun m hm => hmin m hm.1 hm.2

private lemma plus3_mod8_lt4_spec (n : ℕ) (hn : n % 8 < 4) :
    D n (n + 7 - 2 * (n % 8)) = 3 ∧
      ∀ m, n ≤ m → D n m = 3 → n + 7 - 2 * (n % 8) ≤ m := by
  have hdec : ∀ r < 4, D r (7 - r) = 3 ∧ ∀ c, r ≤ c → c < 7 - r → D r c ≠ 3 := by decide
  obtain ⟨hD, hno⟩ := hdec (n % 8) hn
  constructor
  · rw [same8 (x := n) (y := n + 7 - 2 * (n % 8)) (by omega),
      show (n + 7 - 2 * (n % 8)) % 8 = 7 - n % 8 by omega]
    exact hD
  · intro m hm hDm
    by_contra hlt
    rw [same8 (x := n) (y := m) (by omega)] at hDm
    exact hno (m % 8) (by omega) (by omega) hDm

private lemma plus3_mod16_four_spec (n : ℕ) (hn : n % 16 = 4) :
    D n (n + 5) = 3 ∧ ∀ m, n ≤ m → D n m = 3 → n + 5 ≤ m := by
  have hD : D 4 9 = 3 := by decide
  have hno : ∀ c, 4 ≤ c → c < 9 → D 4 c ≠ 3 := by decide
  constructor
  · rw [same16 (x := n) (y := n + 5) (by omega), hn, show (n + 5) % 16 = 9 by omega]
    exact hD
  · intro m hm hDm
    by_contra hlt
    rw [same16 (x := n) (y := m) (by omega), hn] at hDm
    exact hno (m % 16) (by omega) (by omega) hDm

private lemma plus3_mod16_five_spec (n : ℕ) (hn : n % 16 = 5) :
    D n (n + 3) = 3 ∧ ∀ m, n ≤ m → D n m = 3 → n + 3 ≤ m := by
  have hD : D 5 8 = 3 := by decide
  have hno : ∀ c, 5 ≤ c → c < 8 → D 5 c ≠ 3 := by decide
  constructor
  · rw [same16 (x := n) (y := n + 3) (by omega), hn, show (n + 3) % 16 = 8 by omega]
    exact hD
  · intro m hm hDm
    by_contra hlt
    rw [same16 (x := n) (y := m) (by omega), hn] at hDm
    exact hno (m % 16) (by omega) (by omega) hDm

private lemma plus3_mod8_seven_spec (n : ℕ) (hn : n % 8 = 7) :
    D n (n + 2 ^ (padicValNat 2 (n + 1) - 2)) = 3 ∧
      ∀ m, n ≤ m → D n m = 3 → n + 2 ^ (padicValNat 2 (n + 1) - 2) ≤ m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hv : padicValNat 2 (2 * k + 1 + 1) = padicValNat 2 (k + 1) + 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      exact padicValNat_two_even (by omega)
    have hk_mod4 : k % 4 = 3 := by omega
    have hvk_ge2 : 2 ≤ padicValNat 2 (k + 1) := by
      obtain ⟨q, hq⟩ : ∃ q, k + 1 = 2 * (2 * (q + 1)) := ⟨(k - 3) / 4, by omega⟩
      rw [hq, padicValNat_two_even (by omega), padicValNat_two_even (by omega)]
      omega
    have hpow_step : 2 ^ (padicValNat 2 (2 * k + 1 + 1) - 2) =
        2 * 2 ^ (padicValNat 2 (k + 1) - 2) := by
      rw [hv]
      conv_lhs => rw [show padicValNat 2 (k + 1) + 1 - 2 =
        (padicValNat 2 (k + 1) - 2) + 1 by omega, pow_succ']
    have hpow_p2 : 2 ^ (padicValNat 2 (k + 1) - 1) = 2 * 2 ^ (padicValNat 2 (k + 1) - 2) := by
      conv_lhs => rw [show padicValNat 2 (k + 1) - 1 =
        (padicValNat 2 (k + 1) - 2) + 1 by omega, pow_succ']
    have hpow_pos : 1 ≤ 2 ^ (padicValNat 2 (k + 1) - 2) := Nat.one_le_two_pow
    have hk3 : D k (k + 2 ^ (padicValNat 2 (k + 1) - 2)) = 3 ∧
        ∀ j, k ≤ j → D k j = 3 → k + 2 ^ (padicValNat 2 (k + 1) - 2) ≤ j := by
      have hcases : k % 8 = 3 ∨ k % 8 = 7 := by omega
      rcases hcases with hk3 | hk7
      · have hvk : padicValNat 2 (k + 1) = 2 := by
          obtain ⟨q, hq⟩ : ∃ q, k + 1 = 2 * (2 * (2 * q + 1)) := ⟨k / 8, by omega⟩
          rw [hq, padicValNat_two_even (by omega), padicValNat_two_even (by omega),
            padicValNat_two_odd (by omega)]
        rw [hvk, show 2 - 2 = 0 by omega, pow_zero]
        have h := plus3_mod8_lt4_spec k (by omega)
        rwa [hk3, show k + 7 - 2 * 3 = k + 1 by omega] at h
      · exact ih k (by omega) hk7
    obtain ⟨hwit, hmin⟩ := hk3
    obtain ⟨_, hmin2⟩ := plus2_odd_spec k (by omega)
    constructor
    · rw [hpow_step, show 2 * k + 1 + 2 * 2 ^ (padicValNat 2 (k + 1) - 2) =
        2 * (k + 2 ^ (padicValNat 2 (k + 1) - 2)) + 1 by omega, D_odd_odd]
      exact hwit
    · intro m hm hD
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · rw [D_odd_even] at hD
        have hle := hmin2 j (by omega) (by omega)
        omega
      · rw [D_odd_odd] at hD
        have hle := hmin j (by omega) hD
        omega

private lemma plus3_mod8_six_spec (n : ℕ) (hn : n % 8 = 6) :
    D n (n + 2 ^ (padicValNat 2 (n + 2) - 2)) = 3 ∧
      ∀ m, n ≤ m → D n m = 3 → n + 2 ^ (padicValNat 2 (n + 2) - 2) ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  have hv : padicValNat 2 (2 * k + 2) = padicValNat 2 (k + 1) + 1 := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega]
    exact padicValNat_two_even (by omega)
  have hvk_ge2 : 2 ≤ padicValNat 2 (k + 1) := by
    obtain ⟨q, hq⟩ : ∃ q, k + 1 = 2 * (2 * (q + 1)) := ⟨(k - 3) / 4, by omega⟩
    rw [hq, padicValNat_two_even (by omega), padicValNat_two_even (by omega)]
    omega
  have hpow_step : 2 ^ (padicValNat 2 (2 * k + 2) - 2) =
      2 * 2 ^ (padicValNat 2 (k + 1) - 2) := by
    rw [hv]
    conv_lhs => rw [show padicValNat 2 (k + 1) + 1 - 2 =
      (padicValNat 2 (k + 1) - 2) + 1 by omega, pow_succ']
  have hpow_p2 : 2 ^ (padicValNat 2 (k + 1) - 1) = 2 * 2 ^ (padicValNat 2 (k + 1) - 2) := by
    conv_lhs => rw [show padicValNat 2 (k + 1) - 1 =
      (padicValNat 2 (k + 1) - 2) + 1 by omega, pow_succ']
  have hk3 : D k (k + 2 ^ (padicValNat 2 (k + 1) - 2)) = 3 ∧
      ∀ j, k ≤ j → D k j = 3 → k + 2 ^ (padicValNat 2 (k + 1) - 2) ≤ j := by
    have hcases : k % 8 = 3 ∨ k % 8 = 7 := by omega
    rcases hcases with hk3 | hk7
    · have hvk : padicValNat 2 (k + 1) = 2 := by
        obtain ⟨q, hq⟩ : ∃ q, k + 1 = 2 * (2 * (2 * q + 1)) := ⟨k / 8, by omega⟩
        rw [hq, padicValNat_two_even (by omega), padicValNat_two_even (by omega),
          padicValNat_two_odd (by omega)]
      rw [hvk, show 2 - 2 = 0 by omega, pow_zero]
      have h := plus3_mod8_lt4_spec k (by omega)
      rwa [hk3, show k + 7 - 2 * 3 = k + 1 by omega] at h
    · exact plus3_mod8_seven_spec k hk7
  obtain ⟨hwit, hmin⟩ := hk3
  obtain ⟨_, hmin2⟩ := plus2_odd_spec k (by omega)
  constructor
  · rw [hpow_step, show 2 * k + 2 * 2 ^ (padicValNat 2 (k + 1) - 2) =
      2 * (k + 2 ^ (padicValNat 2 (k + 1) - 2)) by omega, D_double_double]
    exact hwit
  · intro m hm hD
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [D_double_double] at hD
      have hle := hmin j (by omega) hD
      omega
    · rw [D_even_odd] at hD
      have hle := hmin2 j (by omega) (by omega)
      omega

private lemma plus3_mod16_thirteen_spec (n : ℕ) (hn : n % 16 = 13) :
    D n (n + 2 ^ (padicValNat 2 (n + 3) - 2)) = 3 ∧
      ∀ m, n ≤ m → D n m = 3 → n + 2 ^ (padicValNat 2 (n + 3) - 2) ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have hk6 : k % 8 = 6 := by omega
  have hv : padicValNat 2 (2 * k + 1 + 3) = padicValNat 2 (k + 2) + 1 := by
    rw [show 2 * k + 1 + 3 = 2 * (k + 2) by omega]
    exact padicValNat_two_even (by omega)
  have hvk_ge3 : 3 ≤ padicValNat 2 (k + 2) := by
    obtain ⟨q, hq⟩ : ∃ q, k + 2 = 2 * (2 * (2 * (q + 1))) := ⟨(k - 6) / 8, by omega⟩
    rw [hq, padicValNat_two_even (by omega), padicValNat_two_even (by omega),
      padicValNat_two_even (by omega)]
    omega
  have hpow_step : 2 ^ (padicValNat 2 (2 * k + 1 + 3) - 2) =
      2 * 2 ^ (padicValNat 2 (k + 2) - 2) := by
    rw [hv]
    conv_lhs => rw [show padicValNat 2 (k + 2) + 1 - 2 =
      (padicValNat 2 (k + 2) - 2) + 1 by omega, pow_succ']
  have hpow_p2 : 2 ^ (padicValNat 2 (k + 2) - 1) = 2 * 2 ^ (padicValNat 2 (k + 2) - 2) := by
    conv_lhs => rw [show padicValNat 2 (k + 2) - 1 =
      (padicValNat 2 (k + 2) - 2) + 1 by omega, pow_succ']
  have hpow_pos : 1 ≤ 2 ^ (padicValNat 2 (k + 2) - 2) := Nat.one_le_two_pow
  obtain ⟨hwit, hmin⟩ := plus3_mod8_six_spec k hk6
  obtain ⟨_, hmin2⟩ := plus2_mod4_two_spec k (by omega)
  constructor
  · rw [hpow_step, show 2 * k + 1 + 2 * 2 ^ (padicValNat 2 (k + 2) - 2) =
      2 * (k + 2 ^ (padicValNat 2 (k + 2) - 2)) + 1 by omega, D_odd_odd]
    exact hwit
  · intro m hm hD
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [D_odd_even] at hD
      have hle := hmin2 j (by omega) (by omega)
      omega
    · rw [D_odd_odd] at hD
      have hle := hmin j (by omega) hD
      omega

private lemma plus3_mod16_twelve_spec (n : ℕ) (hn : n % 16 = 12) :
    D n (n + 2 ^ (padicValNat 2 (n + 4) - 2)) = 3 ∧
      ∀ m, n ≤ m → D n m = 3 → n + 2 ^ (padicValNat 2 (n + 4) - 2) ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  have hk6 : k % 8 = 6 := by omega
  have hv : padicValNat 2 (2 * k + 4) = padicValNat 2 (k + 2) + 1 := by
    rw [show 2 * k + 4 = 2 * (k + 2) by omega]
    exact padicValNat_two_even (by omega)
  have hvk_ge3 : 3 ≤ padicValNat 2 (k + 2) := by
    obtain ⟨q, hq⟩ : ∃ q, k + 2 = 2 * (2 * (2 * (q + 1))) := ⟨(k - 6) / 8, by omega⟩
    rw [hq, padicValNat_two_even (by omega), padicValNat_two_even (by omega),
      padicValNat_two_even (by omega)]
    omega
  have hpow_step : 2 ^ (padicValNat 2 (2 * k + 4) - 2) =
      2 * 2 ^ (padicValNat 2 (k + 2) - 2) := by
    rw [hv]
    conv_lhs => rw [show padicValNat 2 (k + 2) + 1 - 2 =
      (padicValNat 2 (k + 2) - 2) + 1 by omega, pow_succ']
  have hpow_p2 : 2 ^ (padicValNat 2 (k + 2) - 1) = 2 * 2 ^ (padicValNat 2 (k + 2) - 2) := by
    conv_lhs => rw [show padicValNat 2 (k + 2) - 1 =
      (padicValNat 2 (k + 2) - 2) + 1 by omega, pow_succ']
  obtain ⟨hwit, hmin⟩ := plus3_mod8_six_spec k hk6
  obtain ⟨_, hmin2⟩ := plus2_mod4_two_spec k (by omega)
  constructor
  · rw [hpow_step, show 2 * k + 2 * 2 ^ (padicValNat 2 (k + 2) - 2) =
      2 * (k + 2 ^ (padicValNat 2 (k + 2) - 2)) by omega, D_double_double]
    exact hwit
  · intro m hm hD
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [D_double_double] at hD
      have hle := hmin j (by omega) hD
      omega
    · rw [D_even_odd] at hD
      have hle := hmin2 j (by omega) (by omega)
      omega

private lemma f_lt4 (n : ℕ) (hn : n % 8 < 4) : a n = n + 7 - 2 * (n % 8) := by
  obtain ⟨hD, hmin⟩ := plus3_mod8_lt4_spec n hn
  exact a_eq_of_spec (by omega) hD hmin

private lemma f_4 (n : ℕ) (hn : n % 16 = 4) : a n = n + 5 := by
  obtain ⟨hD, hmin⟩ := plus3_mod16_four_spec n hn
  exact a_eq_of_spec (by omega) hD hmin

private lemma f_12 (n : ℕ) (hn : n % 16 = 12) : a n = n + 2 ^ (padicValNat 2 (n + 4) - 2) := by
  obtain ⟨hD, hmin⟩ := plus3_mod16_twelve_spec n hn
  exact a_eq_of_spec (Nat.le_add_right _ _) hD hmin

private lemma f_5 (n : ℕ) (hn : n % 16 = 5) : a n = n + 3 := by
  obtain ⟨hD, hmin⟩ := plus3_mod16_five_spec n hn
  exact a_eq_of_spec (by omega) hD hmin

private lemma f_13 (n : ℕ) (hn : n % 16 = 13) : a n = n + 2 ^ (padicValNat 2 (n + 3) - 2) := by
  obtain ⟨hD, hmin⟩ := plus3_mod16_thirteen_spec n hn
  exact a_eq_of_spec (Nat.le_add_right _ _) hD hmin

private lemma f_6 (n : ℕ) (hn : n % 8 = 6) : a n = n + 2 ^ (padicValNat 2 (n + 2) - 2) := by
  obtain ⟨hD, hmin⟩ := plus3_mod8_six_spec n hn
  exact a_eq_of_spec (Nat.le_add_right _ _) hD hmin

private lemma f_7 (n : ℕ) (hn : n % 8 = 7) : a n = n + 2 ^ (padicValNat 2 (n + 1) - 2) := by
  obtain ⟨hD, hmin⟩ := plus3_mod8_seven_spec n hn
  exact a_eq_of_spec (Nat.le_add_right _ _) hD hmin

private lemma a_spec (n : ℕ) :
    n ≤ a n ∧ D n (a n) = 3 ∧ ∀ m : ℕ, n ≤ m → D n m = 3 → a n ≤ m := by
  have hcases :
      n % 8 < 4 ∨ n % 16 = 4 ∨ n % 16 = 12 ∨ n % 16 = 5 ∨
        n % 16 = 13 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h
  · rw [f_lt4 n h]; obtain ⟨hD, hmin⟩ := plus3_mod8_lt4_spec n h; exact ⟨by omega, hD, hmin⟩
  · rw [f_4 n h]; obtain ⟨hD, hmin⟩ := plus3_mod16_four_spec n h; exact ⟨by omega, hD, hmin⟩
  · rw [f_12 n h]; obtain ⟨hD, hmin⟩ := plus3_mod16_twelve_spec n h
    exact ⟨Nat.le_add_right _ _, hD, hmin⟩
  · rw [f_5 n h]; obtain ⟨hD, hmin⟩ := plus3_mod16_five_spec n h; exact ⟨by omega, hD, hmin⟩
  · rw [f_13 n h]; obtain ⟨hD, hmin⟩ := plus3_mod16_thirteen_spec n h
    exact ⟨Nat.le_add_right _ _, hD, hmin⟩
  · rw [f_6 n h]; obtain ⟨hD, hmin⟩ := plus3_mod8_six_spec n h
    exact ⟨Nat.le_add_right _ _, hD, hmin⟩
  · rw [f_7 n h]; obtain ⟨hD, hmin⟩ := plus3_mod8_seven_spec n h
    exact ⟨Nat.le_add_right _ _, hD, hmin⟩

private lemma range_iff (N : ℕ) :
    (∃ n : ℕ, plus2 n = N ∨ a n = N) ↔ N % 32 ≠ 0 ∧ N % 32 ≠ 1 := by
  constructor
  · rintro ⟨n, h | h⟩
    · by_contra hle
      have hc : N % 32 ≤ 1 := by omega
      obtain ⟨hn, hD, hmin⟩ := plus2_spec n
      rw [h] at hn hD hmin
      have hlt : n < N := by
        by_contra hge
        have heq : n = N := by omega
        subst heq
        rw [(D_eq_zero_iff n n).mpr rfl] at hD
        omega
      obtain ⟨j, hj, hltj, hDj⟩ := nearby hc hlt (by omega) (by omega)
      have hle' := hmin (n + j.val) (by omega) (by omega)
      omega
    · by_contra hle
      have hc : N % 32 ≤ 1 := by omega
      obtain ⟨hn, hD, hmin⟩ := a_spec n
      rw [h] at hn hD hmin
      have hlt : n < N := by
        by_contra hge
        have heq : n = N := by omega
        subst heq
        rw [(D_eq_zero_iff n n).mpr rfl] at hD
        omega
      obtain ⟨j, hj, hltj, hDj⟩ := nearby hc hlt (by omega) (by omega)
      have hle' := hmin (n + j.val) (by omega) (by omega)
      omega
  · rintro ⟨h0, h1⟩
    obtain ⟨m, hm, _, hd, hu, stop⟩ := failure N (by omega)
    have hd23 : D m N = 2 ∨ D m N = 3 := by omega
    refine ⟨m, ?_⟩
    rcases hd23 with hD | hD
    · left
      apply plus2_eq_of_spec (by omega) hD
      intro s hs hDs
      by_contra hlt
      have hms : m < s := by
        by_contra hge
        have heq : m = s := by omega
        subst heq
        rw [(D_eq_zero_iff m m).mpr rfl] at hDs
        omega
      exact stop s (by omega) hms (hDs.trans hD.symm)
    · right
      apply a_eq_of_spec (by omega) hD
      intro s hs hDs
      by_contra hlt
      have hms : m < s := by
        by_contra hge
        have heq : m = s := by omega
        subst heq
        rw [(D_eq_zero_iff m m).mpr rfl] at hDs
        omega
      exact stop s (by omega) hms (hDs.trans hD.symm)

end OMA.P_oeis_a182209_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a182209_c2.main :=
  ⟨OMA.P_oeis_a182209_c2.parent_main,
    ⟨OMA.P_oeis_a182209_c2.plus2_spec, OMA.P_oeis_a182209_c2.a_spec⟩,
    ⟨OMA.P_oeis_a182209_c2.f_lt4, OMA.P_oeis_a182209_c2.f_4, OMA.P_oeis_a182209_c2.f_12,
      OMA.P_oeis_a182209_c2.f_5, OMA.P_oeis_a182209_c2.f_13, OMA.P_oeis_a182209_c2.f_6,
      OMA.P_oeis_a182209_c2.f_7⟩,
    OMA.P_oeis_a182209_c2.range_iff⟩
