import OMAStatements.S_mo_326444
import Mathlib

namespace OMA.W211

open OMA.S_mo_326444 Finset

theorem chi0_eq_sum (m n : ℕ) (hm : 0 < m) :
    chi0 m n = ∑ d ∈ m.divisors with d ∣ n, (ArithmeticFunction.moebius d : ℝ) := by
  have hg : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_right _ hm
  have h : (m.divisors.filter (· ∣ n)) = (Nat.gcd n m).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, h1⟩, hg.ne'⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hm.ne'⟩, h1⟩
  rw [h]
  have key := congrArg (fun f : ArithmeticFunction ℝ => f (Nat.gcd n m))
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at key
  rw [key]
  unfold chi0
  rfl

theorem sum_filter_dvd (D : Finset ℕ) (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ D with d ∣ n, g d = ∑ d ∈ D, g d * ((N / d : ℕ) : ℝ) := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  rfl

theorem chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have h : a * b % 4 = (a % 4) * (b % 4) % 4 := Nat.mul_mod _ _ _
  have ha : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hb : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hx : a % 4 <;> interval_cases hy : b % 4 <;> simp_all

theorem chi4_partial (M : ℕ) :
    ∑ m ∈ Icc 1 M, chi4 m = if M % 4 = 1 ∨ M % 4 = 2 then 1 else 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    unfold chi4
    have : M % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h1 : (M + 1) % 4 = (M % 4 + 1) % 4 := by omega
    rw [h1]
    interval_cases M % 4 <;> norm_num

theorem chi4_partial_abs (M : ℕ) : |∑ m ∈ Icc 1 M, chi4 m| ≤ 1 := by
  rw [chi4_partial]; split_ifs <;> norm_num

theorem chi4_abs (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4; split_ifs <;> norm_num

theorem sum_dvd_chi4 (N d : ℕ) (hd : 0 < d) :
    ∑ n ∈ Icc 1 N with d ∣ n, chi4 n = chi4 d * ∑ m ∈ Icc 1 (N / d), chi4 m := by
  have h : (Icc 1 N).filter (d ∣ ·) = (Icc 1 (N / d)).map ⟨(d * ·), fun x y h => by
      simpa [hd.ne'] using h⟩ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · exact (Nat.le_div_iff_mul_le hd).2 (by linarith [mul_comm d m])
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      show (1 ≤ d * m ∧ d * m ≤ N) ∧ d ∣ d * m
      refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · nlinarith
      · have := (Nat.le_div_iff_mul_le hd).1 h2; linarith [mul_comm d m]
  rw [h, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  exact chi4_mul d m

theorem S2_bound (k N : ℕ) (hk : 0 < k) :
    |∑ n ∈ Icc 1 N, chi4 n * chi0 k n| ≤ ((Nat.divisors k).card : ℝ) := by
  have h : ∑ n ∈ Icc 1 N, chi4 n * chi0 k n
      = ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (chi4 d * ∑ m ∈ Icc 1 (N / d), chi4 m) := by
    calc ∑ n ∈ Icc 1 N, chi4 n * chi0 k n
        = ∑ n ∈ Icc 1 N, ∑ d ∈ k.divisors,
            (if d ∣ n then chi4 n * (ArithmeticFunction.moebius d : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [chi0_eq_sum k n hk, Finset.mul_sum, Finset.sum_filter]
      _ = ∑ d ∈ k.divisors, ∑ n ∈ Icc 1 N,
            (if d ∣ n then chi4 n * (ArithmeticFunction.moebius d : ℝ) else 0) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun d hd => ?_)
          rw [← sum_dvd_chi4 N d (Nat.pos_of_mem_divisors hd), Finset.sum_filter,
            Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          split_ifs <;> ring
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum (fun d _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := d)
    exact_mod_cast this
  have h2 := chi4_abs d
  have h3 := chi4_partial_abs (N / d)
  have := mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)
  have := mul_le_mul h1 this (by positivity) (by norm_num)
  simpa using this

theorem moeb_totient (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / d = (Nat.totient m : ℝ) / m := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun n => (Nat.totient n : ℝ)) (g := fun n => (n : ℝ))).1
    (fun n _ => by exact_mod_cast Nat.sum_totient n) m hm
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℝ) * (b : ℝ))]
    at key
  rw [← key, Finset.sum_div]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdm := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Nat.cast_div hdm hd0]
  field_simp

theorem floor_div_close (Y : ℝ) (hY : 0 ≤ Y) (d : ℕ) (hd : 0 < d) :
    |((⌊Y⌋₊ / d : ℕ) : ℝ) - Y / d| ≤ 1 := by
  set N := ⌊Y⌋₊
  have h1 : (N : ℝ) ≤ Y := Nat.floor_le hY
  have h2 : Y < N + 1 := Nat.lt_floor_add_one Y
  have h3 := Nat.div_add_mod N d
  have h4 := Nat.mod_lt N hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have e1 : (N : ℝ) = d * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) := by exact_mod_cast h3.symm
  have e2 : ((N % d : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast h4
  have e3 : (0 : ℝ) ≤ ((N % d : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ hdR]; nlinarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hdR]; nlinarith

theorem S1_bound (m : ℕ) (hm : 0 < m) (Y : ℝ) (hY : 0 ≤ Y) :
    |∑ n ∈ Icc 1 ⌊Y⌋₊, chi0 m n - Y * ((Nat.totient m : ℝ) / m)|
      ≤ ((Nat.divisors m).card : ℝ) := by
  have hs : ∑ n ∈ Icc 1 ⌊Y⌋₊, chi0 m n = ∑ d ∈ m.divisors,
      (ArithmeticFunction.moebius d : ℝ) * ((⌊Y⌋₊ / d : ℕ) : ℝ) := by
    simp_rw [chi0_eq_sum m _ hm]
    exact sum_filter_dvd _ _ _
  have hm2 : Y * ((Nat.totient m : ℝ) / m) = ∑ d ∈ m.divisors,
      (ArithmeticFunction.moebius d : ℝ) * (Y / d) := by
    rw [← moeb_totient m hm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    ring
  rw [hs, hm2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum (fun d hd => ?_)
  rw [← mul_sub, abs_mul]
  have h1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := d)
    exact_mod_cast this
  have h2 := floor_div_close Y hY d (Nat.pos_of_mem_divisors hd)
  have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  simpa using this

theorem card_div_two_mul (k : ℕ) :
    (Nat.divisors (2 * k)).card ≤ 2 * (Nat.divisors k).card := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  have hsub : Nat.divisors (2 * k) ⊆ Nat.divisors k ∪ (Nat.divisors k).image (2 * ·) := by
    intro d hd
    have hdd := Nat.dvd_of_mem_divisors hd
    rw [Finset.mem_union, Finset.mem_image]
    by_cases h2 : 2 ∣ d
    · obtain ⟨e, rfl⟩ := h2
      right
      refine ⟨e, ?_, rfl⟩
      rw [Nat.mem_divisors]
      exact ⟨Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdd, hk.ne'⟩
    · left
      rw [Nat.mem_divisors]
      have hc : Nat.Coprime d 2 := ((Nat.prime_two.coprime_iff_not_dvd).2 h2).symm
      exact ⟨hc.dvd_of_dvd_mul_left hdd, hk.ne'⟩
  calc (Nat.divisors (2 * k)).card
      ≤ (Nat.divisors k ∪ (Nat.divisors k).image (2 * ·)).card := Finset.card_le_card hsub
    _ ≤ (Nat.divisors k).card + ((Nat.divisors k).image (2 * ·)).card := Finset.card_union_le _ _
    _ ≤ (Nat.divisors k).card + (Nat.divisors k).card := by
        have := Finset.card_image_le (s := Nat.divisors k) (f := (2 * ·)); omega
    _ = 2 * (Nat.divisors k).card := by ring

theorem inner_bound (k : ℕ) (hk : 0 < k) (Y : ℝ) (hY : 0 ≤ Y) :
    |∑ n ∈ Icc 1 ⌊Y⌋₊, (chi0 2 n + chi4 n) * chi0 k n
        - Y * ((Nat.totient (2 * k) : ℝ) / (2 * (k : ℝ)))|
      ≤ 3 * ((Nat.divisors k).card : ℝ) := by
  have hsplit : ∑ n ∈ Icc 1 ⌊Y⌋₊, (chi0 2 n + chi4 n) * chi0 k n
      = ∑ n ∈ Icc 1 ⌊Y⌋₊, chi0 (2 * k) n + ∑ n ∈ Icc 1 ⌊Y⌋₊, chi4 n * chi0 k n := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have : chi0 2 n * chi0 k n = chi0 (2 * k) n := by
      unfold chi0
      by_cases h1 : n.Coprime 2
      · by_cases h2 : n.Coprime k
        · rw [if_pos h1, if_pos h2, if_pos (Nat.Coprime.mul_right h1 h2)]; norm_num
        · rw [if_neg h2, if_neg (fun h => h2 (Nat.coprime_mul_iff_right.1 h).2)]; norm_num
      · rw [if_neg h1, if_neg (fun h => h1 (Nat.coprime_mul_iff_right.1 h).1)]; norm_num
    rw [add_mul, this]
  have h1 := S1_bound (2 * k) (by omega) Y hY
  have h2 := S2_bound k ⌊Y⌋₊ hk
  have h3 : ((Nat.divisors (2 * k)).card : ℝ) ≤ 2 * ((Nat.divisors k).card : ℝ) := by
    exact_mod_cast card_div_two_mul k
  have hc : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [hc] at h1
  rw [hsplit]
  calc _ = |(∑ n ∈ Icc 1 ⌊Y⌋₊, chi0 (2 * k) n
          - Y * ((Nat.totient (2 * k) : ℝ) / (2 * (k : ℝ))))
          + ∑ n ∈ Icc 1 ⌊Y⌋₊, chi4 n * chi0 k n| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

end OMA.W211

open OMA.S_mo_326444 in
theorem OMA.solution : type_of% @OMA.S_mo_326444.main := by
  refine ⟨2, fun X hX k hk => ?_⟩
  set c : ℝ := (Nat.totient (2 * k) : ℝ) / (2 * (k : ℝ))
  set A := Finset.Icc 1 ⌊Real.sqrt X⌋₊
  have heq : (1 / 2 : ℝ) * ∑ a ∈ A, (ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a *
          ∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n
        - (1 / 2 : ℝ) * X * c * ∑ a ∈ A,
            (ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a / (a : ℝ) ^ 2
      = (1 / 2 : ℝ) * ∑ a ∈ A, (ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a *
          (∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n
            - X / (a : ℝ) ^ 2 * c) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  rw [heq]
  have hb : ∀ a ∈ A, |(ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a *
          (∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n
            - X / (a : ℝ) ^ 2 * c)| ≤ 3 * ((Nat.divisors k).card : ℝ) := by
    intro a _
    have hY : 0 ≤ X / (a : ℝ) ^ 2 := by positivity
    have h1 := OMA.W211.inner_bound k hk (X / (a : ℝ) ^ 2) hY
    have hm : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := a)
      exact_mod_cast this
    have hc0 : |chi0 (2 * k) a| ≤ 1 := by unfold chi0; split_ifs <;> norm_num
    rw [abs_mul, abs_mul]
    have hw : |(ArithmeticFunction.moebius a : ℝ)| * |chi0 (2 * k) a| ≤ 1 := by
      have := mul_le_mul hm hc0 (abs_nonneg _) (by norm_num); simpa using this
    have := mul_le_mul hw h1 (abs_nonneg _) (by norm_num)
    simpa using this
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : ((A.card : ℕ) : ℝ) ≤ Real.sqrt X := by
    simp only [A, Nat.card_Icc, add_tsub_cancel_right]
    exact Nat.floor_le (Real.sqrt_nonneg X)
  have htau : (0 : ℝ) ≤ ((Nat.divisors k).card : ℝ) := Nat.cast_nonneg _
  rw [abs_mul]
  have hs0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  have : (A.card : ℝ) * (3 * ((Nat.divisors k).card : ℝ))
      ≤ Real.sqrt X * (3 * ((Nat.divisors k).card : ℝ)) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith
