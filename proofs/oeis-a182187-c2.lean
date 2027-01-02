import OMAStatements.S_oeis_a182187_c2

/-!
Proof of OMA.S_oeis_a182187_c2.main.
Credit: @pankajarm (corrected edition oeis-a182187-c2).
The bit-step, mod-8 block decomposition, and `S 2` proof (`parent_main`) are adapted from
`proofs/oeis-a182187.lean` on upstream main by @science-prince (PR 282780), building on
@1-13rm0d (PR 182461), @caa1982 (first proof, PR 62508), and @ishaanko (statement, PR 56492).
-/

namespace OMA.P_oeis_a182187_c2

open OMA.S_oeis_a182187_c2

private def low (x y : ℕ) : ℕ :=
  (x + y) % 2 + (x / 2 + y / 2) % 2 + (x / 4 + y / 4) % 2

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

private lemma block (p q x y : ℕ) (hx : x < 8) (hy : y < 8) :
    D (8 * p + x) (8 * q + y) = low x y + D p q := by
  rw [step, step ((8 * p + x) / 2), step ((8 * p + x) / 2 / 2),
    show (8 * p + x) / 2 / 2 / 2 = p by omega,
    show (8 * q + y) / 2 / 2 / 2 = q by omega]
  unfold low
  omega

private lemma same (p x y : ℕ) (hx : x < 8 := by omega) (hy : y < 8 := by omega) :
    D (8 * p + x) (8 * p + y) = low x y := by
  rw [block p p x y hx hy, show D p p = 0 by simp [D], add_zero]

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

private lemma parent_main :
    ∀ n : ℕ, Odd n → 3 < n → (S 2 n ↔ ∃ t : ℕ, n = 2 ^ (2 * 2 - 1) * t + 1) := by
  intro n hn _
  change S 2 n ↔ ∃ t : ℕ, n = 8 * t + 1
  constructor
  · intro hs
    have gap : ∀ b < 8, b % 2 = 1 → b ≠ 1 →
        ∃ x < b, low x b = 2 ∧ ∀ c < b, x < c → low x c ≠ 2 := by
      intro b hb ho h
      have : b = 3 ∨ b = 5 ∨ b = 7 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    obtain ⟨q, b, hb, rfl⟩ : ∃ q b, b < 8 ∧ n = 8 * q + b := ⟨n / 8, n % 8, by omega, by omega⟩
    obtain ⟨k, hk⟩ := hn
    by_cases h : b = 1
    · exact ⟨q, by omega⟩
    obtain ⟨x, hx, e, gap'⟩ := gap b hb (by omega) h
    rw [← same q x b] at e
    obtain ⟨y, hy1, hy2, ey⟩ := hs (8 * q + x) (by omega) e.ge e.le
    obtain ⟨c, rfl⟩ : ∃ c, y = 8 * q + c := ⟨y - 8 * q, by omega⟩
    rw [same q x c, e] at ey
    exact (gap' c (by omega) (by omega) ey).elim
  · rintro ⟨q, rfl⟩ m hm h₁ h₂
    obtain ⟨p, x, hx, rfl⟩ : ∃ p x, x < 8 ∧ m = 8 * p + x := ⟨m / 8, m % 8, by omega, by omega⟩
    have e := le_antisymm h₂ h₁
    rw [e]
    rw [block p q x 1 hx (by decide)] at e
    have ne : p ≠ q := by
      intro eq
      subst q
      rw [show x = 0 by omega, show D p p = 0 by simp [D]] at e
      exact absurd e (by decide)
    have nz : D p q ≠ 0 := (D_eq_zero_iff p q).not.2 ne
    have nextBit : ∀ r < 8, low r 1 ≤ 1 → ∃ c < 8, r < c ∧ low r c = 2 := by decide
    obtain ⟨c, hc, hr, ec⟩ := nextBit x hx (by omega)
    exact ⟨8 * p + c, by omega, by omega, (same p x c).trans ec⟩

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

private lemma odd_spec (n : ℕ) (hn : n % 2 = 1) :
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
          show 2 * q + 1 = 2 * q + 1 by rfl, D_even_odd, (D_eq_zero_iff q q).mpr rfl]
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

private lemma mod4_two_spec (n : ℕ) (hn : n % 4 = 2) :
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
  obtain ⟨hwit, hmin⟩ := odd_spec k hk_odd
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

private lemma mod4_zero_spec (n : ℕ) (hn : n % 4 = 0) :
    D n (n + 3) = 2 ∧ ∀ m, n ≤ m → D n m = 2 → n + 3 ≤ m := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ n = 8 * q + r := ⟨n / 8, n % 8, by omega, by omega⟩
  have hr04 : r = 0 ∨ r = 4 := by omega
  rcases hr04 with rfl | rfl
  · constructor
    · rw [show 8 * q + 0 + 3 = 8 * q + 3 by omega, same q 0 3]
      decide
    · intro m hm hD
      by_contra hlt
      obtain ⟨c, rfl⟩ : ∃ c, m = 8 * q + c := ⟨m - 8 * q, by omega⟩
      rw [same q 0 c (by omega) (by omega)] at hD
      have hc : c < 3 := by omega
      interval_cases c <;> exact absurd hD (by decide)
  · constructor
    · rw [show 8 * q + 4 + 3 = 8 * q + 7 by omega, same q 4 7]
      decide
    · intro m hm hD
      by_contra hlt
      obtain ⟨c, rfl⟩ : ∃ c, m = 8 * q + c := ⟨m - 8 * q, by omega⟩
      rw [same q 4 c (by omega) (by omega)] at hD
      have hc1 : 4 ≤ c := by omega
      have hc2 : c < 7 := by omega
      interval_cases c <;> exact absurd hD (by decide)

private lemma a_eq_of_spec {n m0 : ℕ} (hle : n ≤ m0) (hD : D n m0 = 2)
    (hmin : ∀ m, n ≤ m → D n m = 2 → m0 ≤ m) : a n = m0 := by
  unfold a
  apply le_antisymm
  · exact Nat.sInf_le ⟨hle, hD⟩
  · exact le_csInf ⟨m0, hle, hD⟩ fun m hm => hmin m hm.1 hm.2

private lemma formula_odd (n : ℕ) (hn : n % 2 = 1) :
    a n = n + 2 ^ (padicValNat 2 (n + 1) - 1) := by
  obtain ⟨hD, hmin⟩ := odd_spec n hn
  exact a_eq_of_spec (Nat.le_add_right _ _) hD hmin

private lemma formula_mod4_two (n : ℕ) (hn : n % 4 = 2) :
    a n = n + 2 ^ (padicValNat 2 (n + 2) - 1) := by
  obtain ⟨hD, hmin⟩ := mod4_two_spec n hn
  exact a_eq_of_spec (Nat.le_add_right _ _) hD hmin

private lemma formula_mod4_zero (n : ℕ) (hn : n % 4 = 0) :
    a n = n + 3 := by
  obtain ⟨hD, hmin⟩ := mod4_zero_spec n hn
  exact a_eq_of_spec (Nat.le_add_right _ _) hD hmin

private lemma a_spec (n : ℕ) :
    n ≤ a n ∧ D n (a n) = 2 ∧ ∀ m : ℕ, n ≤ m → D n m = 2 → a n ≤ m := by
  have hmod : n % 2 = 1 ∨ n % 4 = 2 ∨ n % 4 = 0 := by omega
  rcases hmod with h | h | h
  · rw [formula_odd n h]
    obtain ⟨hD, hmin⟩ := odd_spec n h
    exact ⟨Nat.le_add_right _ _, hD, hmin⟩
  · rw [formula_mod4_two n h]
    obtain ⟨hD, hmin⟩ := mod4_two_spec n h
    exact ⟨Nat.le_add_right _ _, hD, hmin⟩
  · rw [formula_mod4_zero n h]
    obtain ⟨hD, hmin⟩ := mod4_zero_spec n h
    exact ⟨Nat.le_add_right _ _, hD, hmin⟩

private lemma range_a_iff (N : ℕ) :
    (∃ n : ℕ, a n = N) ↔ N % 8 ≠ 0 ∧ N % 8 ≠ 1 := by
  obtain ⟨q, b, hb, rfl⟩ : ∃ q b, b < 8 ∧ N = 8 * q + b := ⟨N / 8, N % 8, by omega, by omega⟩
  have hmod : (8 * q + b) % 8 = b := by omega
  rw [hmod]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨hle, hD, hmin⟩ := a_spec n
    rw [hn] at hle hD hmin
    obtain ⟨p, x, hx, rfl⟩ : ∃ p x, x < 8 ∧ n = 8 * p + x := ⟨n / 8, n % 8, by omega, by omega⟩
    have hnot : ∀ r < 8, ∀ bb < 2, low r bb ≤ 1 → ∃ c < 8, r < c ∧ low r c = 2 := by decide
    have hsame_not : ∀ r < 8, ∀ bb < 2, r ≤ bb → low r bb ≠ 2 := by decide
    constructor <;> intro hbeq
    · subst hbeq
      rw [block p q x 0 hx (by omega)] at hD
      by_cases hpq : p = q
      · subst hpq
        rw [(D_eq_zero_iff p p).mpr rfl, add_zero] at hD
        exact hsame_not x hx 0 (by omega) (by omega) hD
      · have hnz : D p q ≠ 0 := (D_eq_zero_iff p q).not.2 hpq
        obtain ⟨c, hc, hxc, hec⟩ := hnot x hx 0 (by omega) (by omega)
        have h1 := hmin (8 * p + c) (by omega) ((same p x c).trans hec)
        omega
    · subst hbeq
      rw [block p q x 1 hx (by omega)] at hD
      by_cases hpq : p = q
      · subst hpq
        rw [(D_eq_zero_iff p p).mpr rfl, add_zero] at hD
        exact hsame_not x hx 1 (by omega) (by omega) hD
      · have hnz : D p q ≠ 0 := (D_eq_zero_iff p q).not.2 hpq
        obtain ⟨c, hc, hxc, hec⟩ := hnot x hx 1 (by omega) (by omega)
        have h1 := hmin (8 * p + c) (by omega) ((same p x c).trans hec)
        omega
  · rintro ⟨hb0, hb1⟩
    have hwit : ∀ bb < 8, bb ≠ 0 → bb ≠ 1 →
        ∃ x < bb, low x bb = 2 ∧ ∀ c, x ≤ c → c < bb → low x c ≠ 2 := by decide
    obtain ⟨x, hxb, hlow, hno⟩ := hwit b hb hb0 hb1
    refine ⟨8 * q + x, a_eq_of_spec (by omega) ((same q x b).trans hlow) ?_⟩
    intro m hm hDm
    by_contra hlt
    obtain ⟨c, rfl⟩ : ∃ c, m = 8 * q + c := ⟨m - 8 * q, by omega⟩
    rw [same q x c (by omega) (by omega)] at hDm
    exact hno c (by omega) (by omega) hDm

end OMA.P_oeis_a182187_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a182187_c2.main :=
  ⟨OMA.P_oeis_a182187_c2.parent_main, OMA.P_oeis_a182187_c2.a_spec,
    ⟨OMA.P_oeis_a182187_c2.formula_odd, OMA.P_oeis_a182187_c2.formula_mod4_two,
      OMA.P_oeis_a182187_c2.formula_mod4_zero⟩,
    OMA.P_oeis_a182187_c2.range_a_iff⟩
