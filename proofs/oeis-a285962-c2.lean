import OMAStatements.S_oeis_a285962_c2

namespace OMA.S_oeis_a285962_c2

open Filter Topology

/-! ### Thue-Morse -/

lemma tm_even (m : ℕ) : tm (2 * m) = tm m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · unfold tm
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp

lemma tm_odd (m : ℕ) : tm (2 * m + 1) = 1 - tm m := by
  unfold tm
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2, List.count_cons_self]
  omega

lemma tm_le (n : ℕ) : tm n ≤ 1 := by
  unfold tm
  omega

/-! ### Letter changes and the factor 01 -/

/-- The number of j < n with t(j) ≠ t(j+1). -/
def ch (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j ≠ tm (j + 1) then 1 else 0

lemma ch_succ (n : ℕ) : ch (n + 1) = ch n + if tm n ≠ tm (n + 1) then 1 else 0 :=
  Finset.sum_range_succ _ _

lemma ch_le (n : ℕ) : ch n ≤ n := by
  induction n with
  | zero => simp [ch]
  | succ n ih => rw [ch_succ]; split_ifs <;> omega

lemma ch_two_mul (m : ℕ) : (ch (2 * m) : ℤ) = 2 * m - ch m := by
  induction m with
  | zero => simp [ch]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, ch_succ, ch_succ, ch_succ m]
    have e1 : tm (2 * m + 1) = 1 - tm m := tm_odd m
    have e2 : tm (2 * m + 1 + 1) = tm (m + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, tm_even]
    have e0 : tm (2 * m) = tm m := tm_even m
    rw [e0, e1, e2]
    have := tm_le m
    have := tm_le (m + 1)
    push_cast
    split_ifs <;> omega

lemma ch_two_mul_add_one (m : ℕ) : (ch (2 * m + 1) : ℤ) = 2 * m + 1 - ch m := by
  rw [ch_succ, tm_even, tm_odd]
  have := tm_le m
  push_cast
  rw [ch_two_mul]
  split_ifs <;> omega

/-- E(n) = 3 ch(n) - 2n. -/
def E (n : ℕ) : ℤ := 3 * (ch n : ℤ) - 2 * n

lemma E_bound (n : ℕ) : |E n| ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp [E, ch]
      · simp [E, ch, tm]
    · obtain ⟨m, hm | hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have hm1 : 1 ≤ m := by omega
        have hlog : Nat.log 2 n = Nat.log 2 m + 1 := by
          rw [Nat.log_of_one_lt_of_le (by norm_num) h, show n / 2 = m by omega]
        have hE : E n = -E m := by
          unfold E
          rw [hm, ch_two_mul]
          push_cast
          ring
        rw [hE, abs_neg, hlog]
        have := ih m (by omega)
        push_cast
        linarith
      · have hlog : Nat.log 2 n = Nat.log 2 m + 1 := by
          rw [Nat.log_of_one_lt_of_le (by norm_num) h, show n / 2 = m by omega]
        have hE : E n = 1 - E m := by
          unfold E
          rw [hm, ch_two_mul_add_one]
          push_cast
          ring
        rw [hE, hlog]
        have := ih m (by omega)
        push_cast
        have := abs_sub (1 : ℤ) (E m)
        have : |(1 : ℤ)| = 1 := by norm_num
        linarith

/-- The number of j < n with t(j) t(j+1) = 01. -/
def c01 (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j = 0 ∧ tm (j + 1) = 1 then 1 else 0

lemma c01_succ (n : ℕ) : c01 (n + 1) = c01 n + if tm n = 0 ∧ tm (n + 1) = 1 then 1 else 0 :=
  Finset.sum_range_succ _ _

lemma two_c01 (n : ℕ) : 2 * c01 n = ch n + tm n := by
  induction n with
  | zero => simp [c01, ch, tm]
  | succ n ih =>
    rw [c01_succ, ch_succ]
    have := tm_le n
    have := tm_le (n + 1)
    split_ifs <;> omega

/-! ### Zeros of t -/

/-- The number of j < n with t(j) = 0. -/
def zc (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j = 0 then 1 else 0

lemma zc_succ (n : ℕ) : zc (n + 1) = zc n + if tm n = 0 then 1 else 0 :=
  Finset.sum_range_succ _ _

lemma zc_two_mul (m : ℕ) : zc (2 * m) = m := by
  induction m with
  | zero => simp [zc]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, zc_succ, zc_succ, ih, tm_odd, tm_even]
    have := tm_le m
    split_ifs <;> omega

lemma zc_bound (p : ℕ) : p ≤ 2 * zc p + 1 ∧ 2 * zc p ≤ p + 1 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, p = 2 * m ∨ p = 2 * m + 1 := ⟨p / 2, by omega⟩
  · rw [zc_two_mul]; omega
  · rw [zc_succ, zc_two_mul]; split_ifs <;> omega

lemma log_le (k : ℕ) : Nat.log 2 (2 * k + 1) ≤ k := by
  have h : 2 * k + 1 < 2 ^ (k + 1) := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  have := Nat.log_lt_of_lt_pow (by omega) h
  omega

/-! ### The scan of 01 -> 1 -/

lemma pos_succ (k : ℕ) : pos (k + 1) =
    if tm (pos k) = 0 ∧ tm (pos k + 1) = 1 then pos k + 2 else pos k + 1 := rfl

/-- Z(k): the number of zeros among the first k output letters. -/
noncomputable def Z (k : ℕ) : ℕ := Nat.count (fun j => w j = 0) k

lemma Z_succ (k : ℕ) : Z (k + 1) = Z k + if w k = 0 then 1 else 0 := by
  unfold Z
  rw [Nat.count_succ]

/-- Every factor 01 read so far was replaced by 1: k output letters use pos k letters of t. -/
lemma inv (k : ℕ) : k + c01 (pos k) = pos k ∧ Z k + c01 (pos k) = zc (pos k) := by
  induction k with
  | zero => simp [pos, Z, c01, zc]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    by_cases hm : tm (pos k) = 0 ∧ tm (pos k + 1) = 1
    · have hp : pos (k + 1) = pos k + 2 := by rw [pos_succ, if_pos hm]
      have hc : c01 (pos k + 2) = c01 (pos k) + 1 := by
        rw [c01_succ, c01_succ, if_pos hm, if_neg (by omega)]
      have hzc : zc (pos k + 2) = zc (pos k) + 1 := by
        rw [zc_succ, zc_succ, if_pos hm.1, if_neg (by omega)]
      have hw : w k = 1 := by unfold w; rw [if_pos hm]
      rw [hp, hc, hzc, Z_succ, hw]
      constructor
      · omega
      · simp only [one_ne_zero, if_false, add_zero]
        omega
    · have hp : pos (k + 1) = pos k + 1 := by rw [pos_succ, if_neg hm]
      have hc : c01 (pos k + 1) = c01 (pos k) := by rw [c01_succ, if_neg hm, add_zero]
      have hw : w k = tm (pos k) := by unfold w; rw [if_neg hm]
      rw [hp, hc, zc_succ, Z_succ, hw]
      split_ifs <;> omega

/-- |8 Z(k) - 2k| <= log2(2k + 1) + 8, and k <= 8 Z(k) + 8. -/
lemma Z_bound (k : ℕ) :
    |8 * (Z k : ℤ) - 2 * k| ≤ Nat.log 2 (2 * k + 1) + 8 ∧ k ≤ 8 * Z k + 8 := by
  obtain ⟨h1, h2⟩ := inv k
  have h2c := two_c01 (pos k)
  have hE := E_bound (pos k)
  have hch := ch_le (pos k)
  have htm := tm_le (pos k)
  have hz := zc_bound (pos k)
  have hp : pos k ≤ 2 * k + 1 := by omega
  have hlog : Nat.log 2 (pos k) ≤ Nat.log 2 (2 * k + 1) := Nat.log_mono_right hp
  have hlk := log_le k
  unfold E at hE
  rw [abs_le] at hE ⊢
  refine ⟨⟨by omega, by omega⟩, by omega⟩

/-! ### Ones of the output -/

lemma w_le (k : ℕ) : w k ≤ 1 := by
  unfold w
  split_ifs
  · exact le_refl 1
  · exact tm_le _

/-- O(k): the number of ones among the first k output letters. -/
noncomputable def O (k : ℕ) : ℕ := Nat.count (fun j => w j = 1) k

lemma O_succ (k : ℕ) : O (k + 1) = O k + if w k = 1 then 1 else 0 := by
  unfold O
  rw [Nat.count_succ]

lemma Z_add_O (k : ℕ) : Z k + O k = k := by
  induction k with
  | zero => simp [Z, O]
  | succ k ih =>
    rw [Z_succ, O_succ]
    have := w_le k
    split_ifs <;> omega

/-- |8 O(k) - 6k| <= log2(2k + 1) + 8, and 5k <= 8 O(k) + 8. -/
lemma O_bound (k : ℕ) :
    |8 * (O k : ℤ) - 6 * k| ≤ Nat.log 2 (2 * k + 1) + 8 ∧ 5 * k ≤ 8 * O k + 8 := by
  obtain ⟨h1, -⟩ := Z_bound k
  have h := Z_add_O k
  have hlk := log_le k
  rw [abs_le] at h1 ⊢
  refine ⟨⟨by omega, by omega⟩, by omega⟩

/-! ### From the counting bound to the limit -/

lemma ones_infinite : (setOf (fun k => w k = 1)).Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hcount : ∀ k, O k ≤ B + 1 := by
    intro k
    unfold O
    rw [Nat.count_eq_card_filter_range]
    calc ((Finset.range k).filter (fun j => w j = 1)).card
        ≤ (Finset.range (B + 1)).card := by
          apply Finset.card_le_card
          intro j hj
          rw [Finset.mem_filter] at hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB hj.2))
      _ = B + 1 := Finset.card_range _
  have := (O_bound (2 * B + 4)).2
  have := hcount (2 * B + 4)
  omega

lemma a_bound {n : ℕ} (hn : 1 ≤ n) :
    |6 * (a n : ℝ) - 8 * n| ≤ Real.logb 2 (4 * n + 1) + 10 := by
  set k := Nat.nth (fun k => w k = 1) (n - 1) with hk
  have hO : O k = n - 1 := Nat.count_nth_of_infinite ones_infinite (n - 1)
  obtain ⟨h1, h2⟩ := O_bound k
  rw [hO] at h1 h2
  have ha : a n = k + 1 := rfl
  have hk2 : k ≤ 2 * n := by omega
  have hlog : (Nat.log 2 (2 * k + 1) : ℝ) ≤ Real.logb 2 (4 * n + 1) := by
    calc (Nat.log 2 (2 * k + 1) : ℝ) ≤ Real.logb 2 ((2 * k + 1 : ℕ) : ℝ) :=
          Real.natLog_le_logb _ _
      _ ≤ Real.logb 2 (4 * n + 1) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        have : (2 * k + 1 : ℕ) ≤ 4 * n + 1 := by omega
        exact_mod_cast this
  rw [abs_le] at h1
  have hn1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  rw [hn1] at h1
  rw [abs_le, ha]
  push_cast
  have h1a : (8 * ((n : ℤ) - 1) - 6 * k : ℝ) ≥ -(Nat.log 2 (2 * k + 1) + 8 : ℝ) := by
    exact_mod_cast h1.1
  have h1b : (8 * ((n : ℤ) - 1) - 6 * k : ℝ) ≤ (Nat.log 2 (2 * k + 1) + 8 : ℝ) := by
    exact_mod_cast h1.2
  push_cast at h1a h1b
  constructor <;> linarith

lemma tendsto_log_div : Tendsto (fun n : ℕ => (Real.logb 2 (4 * n + 1) + 10) / (n : ℝ))
    atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h4 : Tendsto (fun n : ℕ => (4 * n + 1 : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hlog4 : Tendsto (fun n : ℕ => Real.log (4 * n + 1) / (4 * n + 1)) atTop (𝓝 0) :=
    hlog.comp h4
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h4' : Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (𝓝 4) := tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ =>
      (1 / Real.log 2) * ((Real.log (4 * n + 1) / (4 * n + 1)) * (4 + 1 / (n : ℝ))) +
        10 * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using ((hlog4.mul (h4'.add h2)).const_mul (1 / Real.log 2)).add (h2.const_mul 10)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h4pos : (0 : ℝ) < 4 * n + 1 := by positivity
  unfold Real.logb
  field_simp [hnpos.ne', hl2, h4pos.ne']

/-- Kimberling's conjecture: a(n)/n -> 4/3. -/
theorem conjecture : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (4 / 3)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ n : ℕ in atTop, ‖(a n : ℝ) / n - 4 / 3‖ ≤
      (Real.logb 2 (4 * n + 1) + 10) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := a_bound hn
    rw [Real.norm_eq_abs, show (a n : ℝ) / n - 4 / 3 = (6 * a n - 8 * n) / (6 * n) by
      field_simp; ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 6 * n),
      div_le_div_iff₀ (by positivity) hnpos]
    have hlpos : 0 ≤ Real.logb 2 (4 * n + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    nlinarith
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hb tendsto_log_div

end OMA.S_oeis_a285962_c2

namespace OMA.S_oeis_a285962_c2

open Filter Topology

/-! ### Part (ii): the frequency of 1's in A285960 -/

lemma freq : Tendsto (fun k : ℕ => (((Finset.range k).filter (fun j => w j = 1)).card : ℝ) / k)
    atTop (𝓝 (3 / 4)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ k : ℕ in atTop,
      ‖(((Finset.range k).filter (fun j => w j = 1)).card : ℝ) / k - 3 / 4‖ ≤
      (Real.logb 2 (4 * k + 1) + 10) / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [← Nat.count_eq_card_filter_range]
    change ‖(O k : ℝ) / k - 3 / 4‖ ≤ _
    obtain ⟨h1, -⟩ := O_bound k
    have hlog : (Nat.log 2 (2 * k + 1) : ℝ) ≤ Real.logb 2 (4 * k + 1) := by
      calc (Nat.log 2 (2 * k + 1) : ℝ) ≤ Real.logb 2 ((2 * k + 1 : ℕ) : ℝ) :=
            Real.natLog_le_logb _ _
        _ ≤ Real.logb 2 (4 * k + 1) := by
          apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
          have : (2 * k + 1 : ℕ) ≤ 4 * k + 1 := by omega
          exact_mod_cast this
    rw [abs_le] at h1
    have h1a : (8 * (O k : ℝ) - 6 * k) ≥ -(Nat.log 2 (2 * k + 1) + 8 : ℝ) := by
      exact_mod_cast h1.1
    have h1b : (8 * (O k : ℝ) - 6 * k) ≤ (Nat.log 2 (2 * k + 1) + 8 : ℝ) := by
      exact_mod_cast h1.2
    rw [Real.norm_eq_abs, show (O k : ℝ) / k - 3 / 4 = (8 * O k - 6 * k) / (8 * k) by
      field_simp; ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * k),
      div_le_div_iff₀ (by positivity) hkpos]
    have hlpos : 0 ≤ Real.logb 2 (4 * k + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    have hX : |8 * (O k : ℝ) - 6 * k| ≤ Real.logb 2 (4 * k + 1) + 8 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hX2 := mul_le_mul_of_nonneg_right hX hkpos.le
    nlinarith
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hb tendsto_log_div

end OMA.S_oeis_a285962_c2

namespace OMA.S_oeis_a285962_c2

/-! ### Parts (iii) and (iv): Dekking's morphic description -/

lemma tm2 (m : ℕ) : tm (2 * m + 2) = tm (m + 1) := by
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, tm_even]

lemma tm3 (m : ℕ) : tm (2 * m + 3) = 1 - tm (m + 1) := by
  rw [show 2 * m + 3 = 2 * (m + 1) + 1 by ring, tm_odd]

lemma tmm (m : ℕ) (h : 1 ≤ m) : tm (2 * m - 1) = 1 - tm (m - 1) := by
  rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, tm_odd]

lemma tm_zero : tm 0 = 0 := rfl

lemma tm_one : tm 1 = 1 := by decide

/-- The word read off the Thue-Morse word. -/
def y (m : ℕ) : Letter :=
  if tm m = 0 then (if tm (m + 1) = 1 then .a else .e)
  else if tm (m + 1) = 1 then .b else if tm (m - 1) = 1 then .c else .d

/-- The length of the image of the prefix of length m of y. -/
def S (m : ℕ) : ℕ := 2 * m - if tm (m - 1) = 1 ∧ tm m = 1 then 1 else 0

lemma no111 (m : ℕ) (h1 : 1 ≤ m) (ha : tm (m - 1) = 1) (hb : tm m = 1) (hc : tm (m + 1) = 1) :
    False := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, m = 2 * j ∨ m = 2 * j + 1 := ⟨m / 2, by omega⟩
  · rw [tm_even] at hb
    have := tm_odd j
    rw [hc] at this
    omega
  · rw [show 2 * j + 1 - 1 = 2 * j by omega, tm_even] at ha
    rw [tm_odd] at hb
    omega

lemma block (m : ℕ) :
    S (m + 1) = S m + (mu (y m)).length ∧
    (List.range (mu (y m)).length).map (fun i => y (S m + i)) = mu (y m) := by
  have e0 := tm_even m
  have e1 := tm_odd m
  have e2 := tm2 m
  have e2' : tm (2 * m + 1 + 1) = tm (m + 1) := e2
  have e3 := tm3 m
  have l0 := tm_le m
  have l1 := tm_le (m + 1)
  have l2 := tm_le (m - 1)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [y, S, mu, tm_zero, tm_one, List.range_succ]
    decide
  have em := tmm m hm
  have hS1 : S (m + 1) = 2 * (m + 1) - if tm m = 1 ∧ tm (m + 1) = 1 then 1 else 0 := by
    simp [S]
  interval_cases h0 : tm m <;> interval_cases h1 : tm (m + 1) <;>
    interval_cases h2 : tm (m - 1)
  all_goals first
    | exact (no111 m hm h2 h0 h1).elim
    | skip
  all_goals
    have p1 : 2 * m - 1 + 1 = 2 * m := by omega
    have p2 : 2 * m - 1 + 1 + 1 = 2 * m + 1 := by omega
    norm_num at e0 e1 em
    simp [y, S, mu, h0, h1, h2, List.range_succ, e0, e1, e2', em, p1, p2]
  all_goals omega

lemma prefix_y (n : ℕ) : ((List.range n).map y).flatMap mu = (List.range (S n)).map y := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    obtain ⟨hl, hb⟩ := block n
    rw [List.range_succ, List.map_append, List.flatMap_append, ih, hl, List.range_add,
      List.map_append, List.map_map]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    exact hb.symm

lemma y_fixed : IsFixedPoint y := by
  intro n
  rw [prefix_y n, List.length_map, List.length_range]

lemma y_zero : y 0 = .a := by simp [y, tm_zero, tm_one]

lemma mu_length_pos (x : Letter) : 1 ≤ (mu x).length := by cases x <;> simp [mu]

lemma length_ge (z : ℕ → Letter) (h0 : z 0 = .a) (n : ℕ) (hn : 1 ≤ n) :
    n + 1 ≤ (((List.range n).map z).flatMap mu).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp [h0, mu]
    · have := ih hn'
      have := mu_length_pos (z n)
      omega

lemma fix_unique (z z' : ℕ → Letter) (hz : IsFixedPoint z) (hz' : IsFixedPoint z')
    (h0 : z 0 = .a) (h0' : z' 0 = .a) : ∀ n i, i < n → z i = z' i := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : i = 0 := by omega
      subst this; rw [h0, h0']
    · have hl : (List.range n).map z = (List.range n).map z' := by
        apply List.map_congr_left
        intro x hx
        exact ih x (List.mem_range.mp hx)
      have e := hz n
      have e' := hz' n
      rw [hl] at e
      have E := e.symm.trans e'
      have hlen := length_ge z' h0' n hn
      have hmem := List.map_inj_left.mp E
      exact hmem i (List.mem_range.mpr (by omega))

/-- Every position j of t is read by the scan, or it is the 1 of a factor 01 that the scan
replaced. -/
lemma hit (j : ℕ) : ∃ k, pos k = j ∨ (pos k + 1 = j ∧ tm (pos k) = 0 ∧ tm j = 1) := by
  induction j with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ j ih =>
    obtain ⟨k, hk | ⟨hk1, hk2, hk3⟩⟩ := ih
    · by_cases hm : tm (pos k) = 0 ∧ tm (pos k + 1) = 1
      · exact ⟨k, Or.inr ⟨by omega, hm.1, by rw [← hk]; exact hm.2⟩⟩
      · exact ⟨k + 1, Or.inl (by rw [pos_succ, if_neg hm]; omega)⟩
    · refine ⟨k + 1, Or.inl ?_⟩
      have hm : tm (pos k) = 0 ∧ tm (pos k + 1) = 1 := ⟨hk2, by rw [hk1]; exact hk3⟩
      rw [pos_succ, if_pos hm]; omega

lemma O_eq (k : ℕ) : O k + zc (pos k) = pos k := by
  obtain ⟨h1, h2⟩ := inv k
  have := Z_add_O k
  omega

lemma key (m : ℕ) : (a (m + 1) : ℤ) = 2 * m - c01 (2 * m) + 1 := by
  have e0 := tm_even m
  have e1 := tm_odd m
  have l0 := tm_le m
  have l2 := tm_le (m - 1)
  have hz := zc_two_mul m
  -- the position of the (m+1)-th 1 read by the scan
  obtain ⟨q, hq, hq1, hw1, hzc, hc⟩ : ∃ q, (q = 2 * m ∨ q + 1 = 2 * m) ∧
      ¬ (1 ≤ q ∧ tm (q - 1) = 0 ∧ tm q = 1) ∧
      ((tm q = 0 ∧ tm (q + 1) = 1) ∨ tm q = 1) ∧ q = m + zc q ∧
      (c01 q : ℤ) - q = c01 (2 * m) - 2 * m := by
    by_cases hb : 1 ≤ m ∧ tm (m - 1) = 1 ∧ tm m = 1
    · have em := tmm m hb.1
      have hzc1 := zc_succ (2 * m - 1)
      have hc1 := c01_succ (2 * m - 1)
      rw [show 2 * m - 1 + 1 = 2 * m by omega] at hzc1 hc1
      refine ⟨2 * m - 1, Or.inr (by omega), ?_, ?_, ?_, ?_⟩
      · intro h; omega
      · left; rw [show 2 * m - 1 + 1 = 2 * m by omega]; omega
      · split_ifs at hzc1 <;> omega
      · rw [if_pos (by omega)] at hc1; push_cast [hc1]; omega
    · refine ⟨2 * m, Or.inl rfl, ?_, ?_, by omega, rfl⟩
      · intro h
        have em := tmm m (by omega)
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [tm_zero] at h
        · omega
      · rcases Nat.eq_zero_or_pos (tm m) with h | h
        · left; omega
        · right; omega
  obtain ⟨k, hk | ⟨hk1, hk2, hk3⟩⟩ := hit q
  · have hwk : w k = 1 := by
      unfold w; rw [hk]
      rcases hw1 with h | h
      · rw [if_pos h]
      · rw [if_neg (by omega), h]
    have hO : O k = m := by have := O_eq k; rw [hk] at this; omega
    have ha : a (m + 1) = k + 1 := by
      unfold a
      rw [show m + 1 - 1 = m by omega, ← hO]
      unfold O
      rw [Nat.nth_count (p := fun j => w j = 1) hwk]
    have hinv := (inv k).1
    rw [hk] at hinv
    rw [ha]
    push_cast
    omega
  · exfalso; exact hq1 ⟨by omega, by rw [show q - 1 = pos k by omega]; exact hk2, hk3⟩

lemma diff (m : ℕ) : (a (m + 2) : ℤ) - a (m + 1) = lam (y m) := by
  rw [key (m + 1), key m]
  have h1 := c01_succ (2 * m)
  have h2 := c01_succ (2 * m + 1)
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, h2, h1]
  have e0 := tm_even m
  have e1 := tm_odd m
  have e2 : tm (2 * m + 1 + 1) = tm (m + 1) := tm2 m
  have l0 := tm_le m
  have l1 := tm_le (m + 1)
  rw [e0, e1, e2]
  push_cast
  interval_cases h0 : tm m <;> interval_cases h1' : tm (m + 1) <;>
    simp [y, lam, h0, h1'] <;> (try split_ifs) <;> (try simp) <;> ring

end OMA.S_oeis_a285962_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a285962_c2.main := by
  refine ⟨OMA.S_oeis_a285962_c2.conjecture, OMA.S_oeis_a285962_c2.freq,
    ⟨OMA.S_oeis_a285962_c2.y, OMA.S_oeis_a285962_c2.y_fixed, OMA.S_oeis_a285962_c2.y_zero⟩, ?_⟩
  intro z hz h0 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hzy := OMA.S_oeis_a285962_c2.fix_unique z OMA.S_oeis_a285962_c2.y hz
    OMA.S_oeis_a285962_c2.y_fixed h0 OMA.S_oeis_a285962_c2.y_zero (m + 1) m (by omega)
  rw [show m + 1 - 1 = m by omega, hzy, show m + 1 + 1 = m + 2 by ring]
  exact OMA.S_oeis_a285962_c2.diff m
