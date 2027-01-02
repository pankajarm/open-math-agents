import OMAStatements.S_oeis_a341309_c2
import Mathlib

/-!
# Proof of `oeis-a341309-c2`

Credit: `@pankajarm`; extending the parent statement and proof of `oeis-a341309` by `@ceejcake`
(PR 23612, PR 25462), `@jagraj28` (PR 51604), and `@keeperxy` (PR 248309).

1. Conjecture 1 (`a n = parts n`) follows the parent proof structure via the triangular threshold
   `d ≤ t n ↔ d * (d + 1) ≤ 2 * n`.
2. Conjecture 2 (`a n = ∑ k ∈ Icc 1 (A351846 n), A352269 n k`) uses `k ≤ A351846 n ↔
   (2 * k - 1) * (2 * k) ≤ 2 * n` and reindexes `k ↦ 2 * k - 1` onto the odd divisors `d ≤ t n`.
3. For `A204217(n) - A352446(n)`, expanding `Ring.inverse (1 - X^k) = ∑_{m ≥ 0} X^(k*m)` shows
   that `[X^n] A204217_gf N` stabilizes for all `N ≥ n` to the total number of parts in all
   consecutive-part partitions of `n`, which splits by parity of `k` into `parts n + A352446 n`.
-/

namespace OMA_A341309_C2

open OMA.S_oeis_a341309_c2 Finset

private lemma le_t_iff (n d : ℕ) : d ≤ t n ↔ d * (d + 1) ≤ 2 * n := by
  have : 1 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt.2 (by omega)
  rw [t, Nat.le_div_iff_mul_le (by norm_num),
    show d * 2 ≤ Nat.sqrt (8 * n + 1) - 1 ↔ 2 * d + 1 ≤ Nat.sqrt (8 * n + 1) by omega,
    Nat.le_sqrt]
  grind

private lemma le_A351846_iff (n k : ℕ) (hk : 1 ≤ k) :
    k ≤ A351846 n ↔ (2 * k - 1) * (2 * k) ≤ 2 * n := by
  rw [A351846, Nat.le_div_iff_mul_le (by norm_num),
    show k * 4 ≤ Nat.sqrt (8 * n + 1) + 1 ↔ 4 * k - 1 ≤ Nat.sqrt (8 * n + 1) by omega,
    Nat.le_sqrt]
  have h1 : 1 ≤ 4 * k := by omega
  have h2 : 1 ≤ 2 * k := by omega
  zify [h1, h2]
  constructor <;> intro h <;> nlinarith

private lemma sum_consec_odd (x j : ℕ) :
    ∑ i ∈ range (2 * j + 1), (x + i) = (2 * j + 1) * (x + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring,
      sum_range_succ, sum_range_succ, ih]
    ring

private lemma two_mul_sum_consec (x k : ℕ) :
    2 * ∑ i ∈ range k, (x + i) = 2 * k * x + k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma sum_consec_eq (x k : ℕ) (hx : 1 ≤ x) (hk : 1 ≤ k) :
    ∑ i ∈ range k, (x + i) = k * (x - 1) + k * (k + 1) / 2 := by
  have hdvd : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  have h2 := two_mul_sum_consec x k
  have h3 : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' hdvd
  have h4 : 2 * (k * (x - 1)) + k * (k + 1) = 2 * k * x + k * (k - 1) := by
    zify [hx, hk]
    ring
  omega

private lemma part1 (n : ℕ) (hn : 1 ≤ n) : a n = parts n := by
  unfold a parts
  rw [sum_congr rfl fun k hk =>
      show k * ((Icc 1 n).filter (fun x => ∑ i ∈ range k, (x + i) = n)).card =
        if k ∣ n ∧ k * (k + 1) ≤ 2 * n then k else 0 from ?_,
    ← sum_filter, filter_filter]
  · refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_range, le_t_iff]
    constructor
    · rintro ⟨⟨hd, _⟩, hodd, hle⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd), hodd, hd, hle⟩
    · grind
  obtain ⟨j, rfl⟩ := (mem_filter.1 hk).2
  simp only [sum_consec_odd]
  have kp : 0 < 2 * j + 1 := by omega
  split_ifs with hc
  · obtain ⟨⟨q, rfl⟩, hq⟩ := hc
    have : j + 1 ≤ q := by nlinarith
    have : q ≤ (2 * j + 1) * q := Nat.le_mul_of_pos_left q kp
    rw [card_eq_one.2 ⟨q - j, ?_⟩, mul_one]
    ext x
    simp only [mem_filter, mem_Icc, mem_singleton, Nat.mul_left_cancel_iff kp]
    omega
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx e =>
      hc ⟨Dvd.intro _ e, by rw [mem_Icc] at hx; nlinarith⟩), mul_zero]

private lemma A352269_eq_ite (n k : ℕ) (hk : 1 ≤ k) :
    A352269 n k = if (2 * k - 1) ∣ n ∧ (2 * k - 1) * (2 * k) ≤ 2 * n then 2 * k - 1 else 0 := by
  unfold A352269
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h2k : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [h2k]
  have hiff :
      (∃ x : ℕ, 1 ≤ x ∧ ∑ i ∈ range (2 * j + 1), (x + i) = n) ↔
        (2 * j + 1) ∣ n ∧ (2 * j + 1) * (2 * (j + 1)) ≤ 2 * n := by
    simp only [sum_consec_odd]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨dvd_mul_right _ _, by nlinarith⟩
    · rintro ⟨⟨q, rfl⟩, hq⟩
      have hqj : j + 1 ≤ q := by nlinarith
      exact ⟨q - j, by omega, by congr 1; omega⟩
  by_cases h : (2 * j + 1) ∣ n ∧ (2 * j + 1) * (2 * (j + 1)) ≤ 2 * n
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private lemma part2 (n : ℕ) (hn : 1 ≤ n) :
    a n = ∑ k ∈ Icc 1 (A351846 n), A352269 n k := by
  have hsum :
      ∑ k ∈ Icc 1 (A351846 n), A352269 n k =
        ∑ k ∈ (Icc 1 (A351846 n)).filter (fun k => (2 * k - 1) ∣ n), (2 * k - 1) := by
    rw [sum_filter]
    refine sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkle : k ≤ A351846 n := (mem_Icc.mp hk).2
    rw [A352269_eq_ite n k hk1, if_congr (and_iff_left ((le_A351846_iff n k hk1).mp hkle)) rfl rfl]
  rw [hsum, a]
  symm
  refine Finset.sum_nbij (fun k => 2 * k - 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, le_t_iff] at hk ⊢
    rcases hk with ⟨⟨hk1, hkle⟩, hdvd⟩
    have hle := (le_A351846_iff n k hk1).mp hkle
    refine ⟨⟨hdvd, by omega⟩, ⟨k - 1, by omega⟩, ?_⟩
    rwa [show 2 * k - 1 + 1 = 2 * k by omega]
  · intro k1 hk1 k2 hk2 h
    simp only [mem_coe, mem_filter, mem_Icc] at hk1 hk2
    dsimp at h
    omega
  · intro d hd
    simp only [mem_coe, mem_filter, Nat.mem_divisors, le_t_iff] at hd
    rcases hd with ⟨⟨hdvd, _⟩, ⟨j, rfl⟩, hle⟩
    refine ⟨j + 1, ?_, by dsimp; omega⟩
    simp only [mem_coe, mem_filter, mem_Icc]
    refine ⟨⟨by omega, (le_A351846_iff n (j + 1) (by omega)).mpr ?_⟩, ?_⟩
    · have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [this]
      nlinarith
    · simpa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using hdvd

private def geomSeries (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if k ∣ m then 1 else 0

private lemma one_sub_X_pow_mul_geomSeries (k : ℕ) (hk : 1 ≤ k) :
    (1 - PowerSeries.X ^ k) * geomSeries k = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [geomSeries, PowerSeries.coeff_mk]
  by_cases hkm : k ≤ m
  · have hm0 : m ≠ 0 := by omega
    rw [if_pos hkm, if_neg hm0]
    have hiff : k ∣ m ↔ k ∣ m - k := by
      constructor
      · rintro ⟨q, hq⟩; exact ⟨q - 1, by rw [Nat.mul_sub_left_distrib, mul_one, ← hq]⟩
      · rintro ⟨q, hq⟩; exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
    by_cases hd : k ∣ m
    · rw [if_pos hd, if_pos (hiff.mp hd)]; ring
    · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h))]; ring
  · rw [if_neg hkm, sub_zero]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [if_neg hm0, if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]

private lemma ring_inverse_one_sub_X_pow (k : ℕ) (hk : 1 ≤ k) :
    Ring.inverse (1 - PowerSeries.X ^ k : PowerSeries ℤ) = geomSeries k := by
  have hu : IsUnit (1 - PowerSeries.X ^ k : PowerSeries ℤ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
      exact isUnit_one)
  have h1 := Ring.mul_inverse_cancel (1 - PowerSeries.X ^ k : PowerSeries ℤ) hu
  have h2 := one_sub_X_pow_mul_geomSeries k hk
  exact hu.mul_left_cancel (h1.trans h2.symm)

private lemma coeff_A204217_term (n k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff n
      ((k : PowerSeries ℤ) * PowerSeries.X ^ (k * (k + 1) / 2) *
        Ring.inverse (1 - PowerSeries.X ^ k)) =
      if k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then (k : ℤ) else 0 := by
  rw [ring_inverse_one_sub_X_pow k hk, mul_assoc,
    show (k : PowerSeries ℤ) = PowerSeries.C (k : ℤ) by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', geomSeries, PowerSeries.coeff_mk]
  by_cases hle : k * (k + 1) / 2 ≤ n
  · rw [if_pos hle]
    by_cases hd : k ∣ (n - k * (k + 1) / 2)
    · simp [hle, hd]
    · simp [hle, hd]
  · simp [hle]

private lemma card_consec_eq_ite (n k : ℕ) (hk1 : 1 ≤ k) :
    ((Icc 1 n).filter (fun x => ∑ i ∈ range k, (x + i) = n)).card =
      if k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then 1 else 0 := by
  have htri_pos : 1 ≤ k * (k + 1) / 2 := by
    have : 2 ≤ k * (k + 1) := by nlinarith
    omega
  split_ifs with hc
  · rcases hc with ⟨hle, q, hq⟩
    rw [card_eq_one]
    refine ⟨q + 1, ?_⟩
    ext x
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨hx1, _⟩, hsum⟩
      rw [sum_consec_eq x k hx1 hk1] at hsum
      have : k * (x - 1) = k * q := by omega
      have : x - 1 = q := Nat.eq_of_mul_eq_mul_left (by omega) this
      omega
    · rintro rfl
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have : q ≤ k * q := Nat.le_mul_of_pos_left q (by omega)
        omega
      · rw [sum_consec_eq (q + 1) k (by omega) hk1]
        simp only [Nat.add_sub_cancel]
        omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx hsum
    have hx1 : 1 ≤ x := (mem_Icc.mp hx).1
    rw [sum_consec_eq x k hx1 hk1] at hsum
    exact hc ⟨by omega, x - 1, by omega⟩

private lemma coeff_A204217_gf_eq (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    PowerSeries.coeff n (A204217_gf N) =
      ((∑ k ∈ Icc 1 n,
        k * ((Icc 1 n).filter (fun x => ∑ i ∈ range k, (x + i) = n)).card : ℕ) : ℤ) := by
  unfold A204217_gf
  rw [map_sum]
  have hsplit : Icc 1 N = Icc 1 n ∪ Icc (n + 1) N := by
    ext k
    simp only [mem_Icc, mem_union]
    omega
  have hdisj : Disjoint (Icc 1 n) (Icc (n + 1) N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [mem_Icc] at hk1 hk2
    omega
  rw [hsplit, sum_union hdisj]
  have htail :
      ∑ k ∈ Icc (n + 1) N,
        PowerSeries.coeff n
          ((k : PowerSeries ℤ) * PowerSeries.X ^ (k * (k + 1) / 2) *
            Ring.inverse (1 - PowerSeries.X ^ k)) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := by have := (mem_Icc.mp hk).1; omega
    rw [coeff_A204217_term n k hk1, if_neg]
    intro h
    have hkgt : n + 1 ≤ k := (mem_Icc.mp hk).1
    have hmul : 2 * (n + 1) ≤ k * (k + 1) := by nlinarith
    omega
  rw [htail, add_zero, Nat.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  rw [coeff_A204217_term n k hk1, card_consec_eq_ite n k hk1]
  split_ifs <;> simp

private lemma part3 (n : ℕ) (hn : 1 ≤ n) :
    (∀ N : ℕ, n ≤ N → PowerSeries.coeff n (A204217_gf N) = (A204217 n : ℤ)) ∧
    a n + A352446 n = A204217 n ∧
    a n = A204217 n - A352446 n := by
  have hA :
      A204217 n =
        ∑ k ∈ Icc 1 n,
          k * ((Icc 1 n).filter (fun x => ∑ i ∈ range k, (x + i) = n)).card := by
    unfold A204217
    rw [coeff_A204217_gf_eq n n hn le_rfl, Int.toNat_natCast]
  have hstab : ∀ N : ℕ, n ≤ N → PowerSeries.coeff n (A204217_gf N) = (A204217 n : ℤ) := by
    intro N hN
    rw [coeff_A204217_gf_eq n N hn hN, hA]
  have hadd : a n + A352446 n = A204217 n := by
    rw [part1 n hn, hA, parts, A352446]
    have hodd : (range (n + 1)).filter Odd = (Icc 1 n).filter Odd := by
      ext k
      simp only [mem_filter, mem_range, mem_Icc]
      constructor
      · rintro ⟨hk, hodd⟩
        refine ⟨⟨?_, by omega⟩, hodd⟩
        rcases hodd with ⟨m, rfl⟩
        omega
      · rintro ⟨⟨_, hk⟩, hodd⟩
        exact ⟨by omega, hodd⟩
    have heven : (Icc 1 n).filter (fun k => ¬ Odd k) = (Icc 1 n).filter Even := by
      ext k
      simp only [mem_filter, Nat.not_odd_iff_even]
    rw [hodd, ← heven, sum_filter_add_sum_filter_not]
  exact ⟨hstab, hadd, by omega⟩

end OMA_A341309_C2

theorem OMA.solution : type_of% @OMA.S_oeis_a341309_c2.main :=
  ⟨OMA_A341309_C2.part1, OMA_A341309_C2.part2, OMA_A341309_C2.part3⟩
