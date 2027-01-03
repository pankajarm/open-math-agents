import OMAStatements.S_oeis_a340527_c2

/-!
# Proof of A340527 (complete edition)

Proves all three conjectures of Omar E. Pol for OEIS A340527:
1. Conjecture 1 (`T(n, k)` equals the sum of divisors of terms in the `k`-th blocks of the
   first `n` rows of A176206) and
2. Conjecture 2 (the sum of row `n` equals `A182738(n)`),
   adapting the current upstream proof of `oeis-a340527` on main (`@1-13rm0d` PR 223002,
   shortening `@eliayousf` PR 30647).
3. Conjecture 3 (symmetric tower built from the symmetric representations of `sigma(n..1)`):
   - Expresses `dyckRegion m` as a nested alternating-square region `regionOf (a235791 m) 0 (m + 1)`
     of cardinality `∑_{j=1}^{2m} (-1)^{j-1} a235791(m, j)^2`.
   - Characterizes the step increments `a235791 (m + 1) j - a235791 m j` via consecutive-integer
     sum lengths of `N = m + 1 = 2^v * u` (`u` odd):
     * The injection `j ↦ j / 2^(v + 1)` from even lengths `≤ k` to odd lengths `≤ k` proves
       `dyckBound m k ≤ dyckBound (m + 1) k`, yielding nesting `dyckRegion m ⊆ dyckRegion (m + 1)`.
     * Pairing odd and even lengths with odd divisors `d ∣ u` proves the squared-step difference
       equals `(2^(v + 1) - 1) * sigma(u) = sigma(N) = A000203 N`, hence
       `(dyckRegion m).card = A024916 m` and `(terrace m).card = A000203 m`.
   - Concludes `(towerBlock n k).card = T n k`, total terrace area equals base area equals
     `A024916 n`, and `(tower n).card = A182738 n`.

Credit: `@pankajarm`; extending `oeis-a340527` by `@esracummings31-blip` (statement PR 25859),
`@eliayousf` (first proof PR 30647), and `@1-13rm0d` (PR 223002, current proof on main).
-/

namespace OMA.S_oeis_a340527_c2

open Finset
open Multiset (replicate le_count_iff_replicate_le sum_replicate mem_of_le mem_replicate)

-- Choosing j copies of d leaves weight n - j * d, for j from one to the multiplicity.
private theorem marked_count {n d : ℕ} (p : Nat.Partition n) (hd : 0 < d) :
    ((range n).filter (fun k => d ∣ n - k ∧ n - k ≤ p.parts.count d * d)).card =
      p.parts.count d := by
  let c := p.parts.count d
  have hr : replicate c d ≤ p.parts := le_count_iff_replicate_le.mp le_rfl
  have mass := congrArg Multiset.sum (tsub_add_cancel_of_le hr)
  simp only [Multiset.sum_add, sum_replicate, nsmul_eq_mul, Nat.cast_id, p.parts_sum] at mass
  have bound {j : ℕ} (hj : j ∈ range c) : (j + 1) * d ≤ c * d :=
    Nat.mul_le_mul_right d (mem_range.mp hj)
  change _ = c
  conv_rhs => rw [← card_range c]
  symm
  refine card_bij (fun j _ => n - (j + 1) * d) ?_ ?_ ?_
  · intro j hj
    have h := bound hj
    have : 0 < (j + 1) * d := by positivity
    simp only [mem_filter, mem_range, Nat.sub_sub_self (show (j + 1) * d ≤ n by omega)]
    exact ⟨by omega, dvd_mul_left _ _, h⟩
  · intro i hi j hj e
    have := bound hi
    have := bound hj
    have : (i + 1) * d = (j + 1) * d := by omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hd this)
  · intro k hk
    obtain ⟨hk, ⟨q, hq⟩, hb⟩ := mem_filter.mp hk
    rw [Nat.mul_comm] at hq
    have : k < n := mem_range.mp hk
    have : 0 < q := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hq; omega
    have : q ≤ c := Nat.le_of_mul_le_mul_right (hq ▸ hb) hd
    refine ⟨q - 1, mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel (by omega), ← hq]
    omega

-- Removing a fixed number of copies of d gives a partition of the smaller weight.
private theorem count_partitions {n k d : ℕ} (hk : k ≤ n) (hd : 0 < d) (hdiv : d ∣ n - k) :
    ((univ : Finset (Nat.Partition n)).filter (fun p => n - k ≤ p.parts.count d * d)).card =
      A000041 k := by
  classical
  let j := (n - k) / d
  let r := replicate j d
  have hj : j * d = n - k := Nat.div_mul_cancel hdiv
  have hr : r.sum = n - k := by simpa [r, sum_replicate] using hj
  let P := {p : Nat.Partition n // n - k ≤ p.parts.count d * d}
  have rem (p : P) : r ≤ p.val.parts :=
    le_count_iff_replicate_le.mp (Nat.div_le_of_le_mul (p.property.trans_eq (Nat.mul_comm _ _)))
  let cut (p : P) : Nat.Partition k :=
    ⟨p.val.parts - r, fun h => p.val.parts_pos (mem_of_le tsub_le_self h), by
      have e := congrArg Multiset.sum (tsub_add_cancel_of_le (rem p))
      simp only [Multiset.sum_add, hr, p.val.parts_sum] at e
      omega⟩
  let glue (p : Nat.Partition k) : P :=
    ⟨⟨p.parts + r, fun h => (Multiset.mem_add.mp h).elim (fun h => p.parts_pos h)
        (fun h => (mem_replicate.mp h).2.symm ▸ hd), by rw [Multiset.sum_add, hr, p.parts_sum, Nat.add_sub_of_le hk]⟩, by
      change n - k ≤ (p.parts + r).count d * d
      simp [r, Nat.add_mul, hj]⟩
  let e : P ≃ Nat.Partition k :=
    ⟨cut, glue, fun p => Subtype.ext (Nat.Partition.ext (tsub_add_cancel_of_le (rem p))),
      fun p => Nat.Partition.ext (add_tsub_cancel_right p.parts r)⟩
  change _ = Fintype.card (Nat.Partition k)
  rw [← Fintype.card_congr e]
  exact (Fintype.card_of_subtype _ (fun p => by simp)).symm

private theorem part_size_count {n d : ℕ} (hd : 0 < d) :
    (∑ k ∈ range n, if d ∣ n - k then A000041 k else 0) =
      ∑ p : Nat.Partition n, p.parts.count d := by
  have expand (p : Nat.Partition n) : p.parts.count d =
      ∑ k ∈ range n, if d ∣ n - k ∧ n - k ≤ p.parts.count d * d then 1 else 0 := by
    rw [sum_boole, marked_count p hd, Nat.cast_id]
  conv_rhs => enter [2, p]; rw [expand p]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  by_cases h : d ∣ n - k
  · simp only [h, if_true, true_and, sum_boole]
    exact (count_partitions (mem_range.mp hk).le hd h).symm
  · simp [h]

-- Sum over part sizes, then over the partitions containing each part.
private theorem convolution (n : ℕ) :
    (∑ k ∈ range n, A000041 k * A000203 (n - k)) = A066186 n := by
  calc
    _ = ∑ k ∈ range n, ∑ d ∈ Icc 1 n, (if d ∣ n - k then A000041 k else 0) * d := by
      refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.mp hk
      have hs : (n - k).divisors = (Icc 1 n).filter (fun d => d ∣ n - k) := by
        ext d
        simp only [Nat.mem_divisors, mem_filter, mem_Icc]
        constructor
        · rintro ⟨h, hn⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans (by omega)⟩, h⟩
        · rintro ⟨_, h⟩
          exact ⟨h, by omega⟩
      simp [A000203, hs, mul_sum, sum_filter, ite_mul]
    _ = ∑ d ∈ Icc 1 n, ∑ p : Nat.Partition n, p.parts.count d * d := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_mul, ← sum_mul, part_size_count (mem_Icc.mp hd).1]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [p.parts_sum]
      exact (mem_finsuppAntidiag.mp p.toFinsuppAntidiag_mem_finsuppAntidiag).1

private def term (k m : ℕ) := A000041 (k - 1) * A000203 (m - k + 1)

private theorem entry {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    T n k = ∑ m ∈ Icc k n, term k m := by
  unfold T A024916 term
  rw [Nat.mul_comm, mul_sum]
  refine sum_bij' (fun i _ => i + k - 1) (fun m _ => m - k + 1) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_Icc] <;> intros <;> first | omega | (congr 2; omega)

private theorem row (m : ℕ) : (∑ k ∈ Icc 1 m, term k m) = A066186 m := by
  rw [← convolution]
  unfold term
  refine sum_bij' (fun k _ => k - 1) (fun j _ => j + 1) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_Icc, mem_range] <;> intros <;> first | omega | (congr 2; omega)

private theorem row_sum_eq (n : ℕ) : ∑ k ∈ Icc 1 n, T n k = A182738 n := by
  unfold A182738
  calc
    _ = ∑ k ∈ Icc 1 n, ∑ m ∈ Icc k n, term k m :=
      sum_congr rfl fun k hk => entry (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    _ = ∑ m ∈ Icc 1 n, ∑ k ∈ Icc 1 m, term k m := by
      simpa only [Ico_add_one_right_eq_Icc] using sum_Ico_Ico_comm 1 (n + 1) term
    _ = _ := sum_congr rfl fun m _ => row m

-- Conjecture 3: symmetric tower built from the A237593 Dyck-path regions and A237270 terraces.

private lemma a235791_one (m : ℕ) : a235791 m 1 = m := by
  simp [a235791]

private lemma a235791_zero_of_gt (m k : ℕ) (hk : m < k) : a235791 m k = 0 := by
  unfold a235791
  split_ifs with h0
  · rfl
  · exact Nat.div_eq_of_lt (by omega)

private lemma tri_succ (k : ℕ) : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h1 : (k + 1) * k = 2 * ((k + 1) * k / 2) :=
      (Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd).symm
    have h2 : (k + 2) * (k + 1) = 2 * ((k + 2) * (k + 1) / 2) :=
      (Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 2)).two_dvd).symm
    have h3 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [show k + 1 + 1 = k + 2 by ring]
    omega

private lemma a235791_antitone (m k : ℕ) (hk : 1 ≤ k) :
    a235791 m (k + 1) ≤ a235791 m k := by
  unfold a235791
  have hk0 : k ≠ 0 := by omega
  have hk1 : k + 1 ≠ 0 := by omega
  simp only [hk0, hk1, ite_false, Nat.add_sub_cancel]
  set q := (m - (k + 1) * k / 2) / (k + 1)
  rcases Nat.eq_zero_or_pos q with hq | hq
  · rw [hq]; exact Nat.zero_le _
  · rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
    have hmul : q * (k + 1) ≤ m - (k + 1) * k / 2 := Nat.div_mul_le_self _ _
    have hle : (k + 1) * k / 2 ≤ m := by
      by_contra hlt
      have : m - (k + 1) * k / 2 = 0 := Nat.sub_eq_zero_of_le (by omega)
      have : q = 0 := by dsimp [q]; rw [this]; simp
      omega
    have htri := tri_succ k
    have h1 : q * (k + 1) + (k + 1) * k / 2 ≤ m := by omega
    have h2 : q * k + k * (k - 1) / 2 ≤ m := by nlinarith
    omega

open Classical

/-- `N` is a sum of `k` consecutive positive integers (`k ≥ 1`). -/
private def IsConsecLen (N k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ t : ℕ, 1 ≤ t ∧ k * t + k * (k - 1) / 2 = N

private lemma a235791_succ_eq (m k : ℕ) (hk : 1 ≤ k) :
    (a235791 (m + 1) k : ℤ) = (a235791 m k : ℤ) + if IsConsecLen (m + 1) k then 1 else 0 := by
  unfold a235791
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ite_false]
  set T := k * (k - 1) / 2
  by_cases hlt : m + 1 < T + k
  · have h1 : (m + 1 - T) / k = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (m - T) / k = 0 := Nat.div_eq_of_lt (by omega)
    have hnc : ¬ IsConsecLen (m + 1) k := by
      rintro ⟨_, t, ht, heq⟩
      have : k ≤ k * t := Nat.le_mul_of_pos_right k ht
      omega
    simp [h1, h2, hnc]
  · have hge : T + k ≤ m + 1 := by omega
    set d := m + 1 - T
    have hd_pos : k ≤ d := by omega
    have hmT : m - T = d - 1 := by omega
    rw [hmT]
    have hdiv_step : d / k = (d - 1) / k + if k ∣ d then 1 else 0 := by
      have h1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.succ_div]
      rw [← h1]
    have hiff : k ∣ d ↔ IsConsecLen (m + 1) k := by
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨hk, t, ?_, ?_⟩
        · by_contra ht0
          have : t = 0 := by omega
          subst this; simp at ht; omega
        · omega
      · rintro ⟨_, t, _, heq⟩
        exact ⟨t, by omega⟩
    rw [hdiv_step]
    by_cases hkd : k ∣ d
    · rw [if_pos hkd, if_pos (hiff.mp hkd)]; push_cast; ring
    · rw [if_neg hkd, if_neg (mt hiff.mpr hkd)]; push_cast; ring

private lemma a235791_sq_diff (m k : ℕ) (hk : 1 ≤ k) :
    (a235791 (m + 1) k : ℤ) ^ 2 - (a235791 m k : ℤ) ^ 2 =
      if IsConsecLen (m + 1) k then (2 * (a235791 (m + 1) k : ℤ) - 1) else 0 := by
  have h := a235791_succ_eq m k hk
  by_cases hc : IsConsecLen (m + 1) k
  · rw [if_pos hc] at h ⊢
    rw [h]; ring
  · rw [if_neg hc] at h ⊢
    rw [h]; ring

private lemma two_mul_consec (k t : ℕ) (hk : 1 ≤ k) :
    2 * (k * t + k * (k - 1) / 2) = k * (2 * t + k - 1) := by
  have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have h1 : k * (2 * t + k - 1) = 2 * (k * t) + k * (k - 1) := by
    zify [hk, show 1 ≤ 2 * t + k by omega]
    ring
  omega

private lemma isConsecLen_odd_iff {N v u j : ℕ} (hN : N = 2 ^ v * u) (_hu : Odd u)
    (hj_odd : Odd j) :
    IsConsecLen N j ↔ j ∣ u ∧ j * j < 2 * N := by
  have hj1 : 1 ≤ j := by obtain ⟨r, rfl⟩ := hj_odd; omega
  have hcop : Nat.Coprime j (2 ^ (v + 1)) :=
    (Nat.coprime_two_right.mpr hj_odd).pow_right (v + 1)
  have h2N : 2 * N = 2 ^ (v + 1) * u := by rw [hN, pow_succ']; ring
  constructor
  · rintro ⟨_, t, ht, heq⟩
    have hmul : j * (2 * t + j - 1) = 2 ^ (v + 1) * u := by
      rw [← h2N, ← heq, two_mul_consec j t hj1]
    have hdvd : j ∣ 2 ^ (v + 1) * u := ⟨2 * t + j - 1, hmul.symm⟩
    have hju : j ∣ u := hcop.dvd_of_dvd_mul_left hdvd
    have hlt : j * j < 2 * N := by
      rw [h2N, ← hmul]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact ⟨hju, hlt⟩
  · rintro ⟨⟨q, hq⟩, hlt⟩
    have h2Nq : 2 * N = j * (2 ^ (v + 1) * q) := by rw [h2N, hq]; ring
    have hgt : j < 2 ^ (v + 1) * q := by
      by_contra hle
      have : j * (2 ^ (v + 1) * q) ≤ j * j := Nat.mul_le_mul_left j (by omega)
      omega
    have heven : Even (2 ^ (v + 1) * q - j + 1) := by
      obtain ⟨r, rfl⟩ := hj_odd
      have hpow : Even (2 ^ (v + 1) * q) := by
        rw [pow_succ', mul_assoc]; exact even_two.mul_right _
      obtain ⟨s, hs⟩ := hpow
      refine ⟨s - r, ?_⟩
      omega
    obtain ⟨t, ht⟩ := heven
    refine ⟨hj1, t, by omega, ?_⟩
    have h2eq : 2 * (j * t + j * (j - 1) / 2) = 2 * N := by
      rw [two_mul_consec j t hj1, h2Nq]
      congr 1
      omega
    omega

private lemma isConsecLen_even_iff {N v u j : ℕ} (hN : N = 2 ^ v * u) (hu : Odd u)
    (hj_even : Even j) (hj1 : 1 ≤ j) :
    IsConsecLen N j ↔ 2 ^ (v + 1) ∣ j ∧ (j / 2 ^ (v + 1)) ∣ u ∧ j * j < 2 * N := by
  have h2N : 2 * N = 2 ^ (v + 1) * u := by rw [hN, pow_succ']; ring
  have hpow_pos : 0 < 2 ^ (v + 1) := by positivity
  constructor
  · rintro ⟨_, t, ht, heq⟩
    have hmul : j * (2 * t + j - 1) = 2 ^ (v + 1) * u := by
      rw [← h2N, ← heq, two_mul_consec j t hj1]
    have hs_odd : Odd (2 * t + j - 1) := by
      obtain ⟨r, rfl⟩ := hj_even
      exact ⟨t + r - 1, by omega⟩
    have hcop : Nat.Coprime (2 ^ (v + 1)) (2 * t + j - 1) :=
      (Nat.coprime_two_left.mpr hs_odd).pow_left (v + 1)
    have h2dvd : 2 ^ (v + 1) ∣ j := hcop.dvd_of_dvd_mul_right ⟨u, hmul⟩
    obtain ⟨d, hd⟩ := h2dvd
    have hdu : d ∣ u := by
      refine ⟨2 * t + j - 1, ?_⟩
      have : 2 ^ (v + 1) * u = 2 ^ (v + 1) * (d * (2 * t + j - 1)) := by
        rw [← hmul, hd]; ring
      exact Nat.eq_of_mul_eq_mul_left hpow_pos this
    have hdiv_eq : j / 2 ^ (v + 1) = d := by rw [hd, Nat.mul_div_cancel_left d hpow_pos]
    have hlt : j * j < 2 * N := by
      rw [h2N, ← hmul]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact ⟨⟨d, hd⟩, hdiv_eq.symm ▸ hdu, hlt⟩
  · rintro ⟨⟨d, hd⟩, hdu, hlt⟩
    have hdiv_eq : j / 2 ^ (v + 1) = d := by rw [hd, Nat.mul_div_cancel_left d hpow_pos]
    rw [hdiv_eq] at hdu
    obtain ⟨q, hq⟩ := hdu
    have h2Nq : 2 * N = j * q := by rw [h2N, hq, hd]; ring
    have hgt : j < q := by
      by_contra hle
      have : j * q ≤ j * j := Nat.mul_le_mul_left j (by omega)
      omega
    have hq_odd : Odd q := by
      by_contra hnq
      rw [Nat.not_odd_iff_even] at hnq
      obtain ⟨s, hs⟩ := hnq
      have : Even u := ⟨d * s, by rw [hq, hs]; ring⟩
      exact (Nat.not_even_iff_odd.mpr hu) this
    have heven : Even (q - j + 1) := by
      obtain ⟨r, rfl⟩ := hj_even
      obtain ⟨s, hs⟩ := hq_odd
      refine ⟨s - r + 1, ?_⟩
      omega
    obtain ⟨t, ht⟩ := heven
    refine ⟨hj1, t, by omega, ?_⟩
    have h2eq : 2 * (j * t + j * (j - 1) / 2) = 2 * N := by
      rw [two_mul_consec j t hj1, h2Nq]
      congr 1
      omega
    omega

private lemma dyckBound_mono (m k : ℕ) : dyckBound m k ≤ dyckBound (m + 1) k := by
  classical
  set N := m + 1
  have hN_pos : 0 < N := by omega
  set v := N.factorization 2
  set u := N / 2 ^ v
  have hpow_dvd : 2 ^ v ∣ N := Nat.ordProj_dvd N 2
  have hN : N = 2 ^ v * u := (Nat.mul_div_cancel' hpow_dvd).symm
  have hu_odd : Odd u := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : N ≠ 0)
  have hdiff : dyckBound (m + 1) k - dyckBound m k =
      ∑ j ∈ Icc 1 k, (-1 : ℤ) ^ (j - 1) * (if IsConsecLen N j then 1 else 0) := by
    unfold dyckBound
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    rw [a235791_succ_eq m j hj1]
    ring
  suffices h0 : 0 ≤ dyckBound (m + 1) k - dyckBound m k by linarith
  rw [hdiff]
  set O := (Icc 1 k).filter (fun j => Odd j ∧ IsConsecLen N j)
  set E := (Icc 1 k).filter (fun j => Even j ∧ IsConsecLen N j)
  have hsplit :
      ∑ j ∈ Icc 1 k, (-1 : ℤ) ^ (j - 1) * (if IsConsecLen N j then 1 else 0) =
        (O.card : ℤ) - (E.card : ℤ) := by
    have h1 : ∀ j ∈ Icc 1 k,
        (-1 : ℤ) ^ (j - 1) * (if IsConsecLen N j then (1 : ℤ) else 0) =
          (if Odd j ∧ IsConsecLen N j then (1 : ℤ) else 0) -
          (if Even j ∧ IsConsecLen N j then (1 : ℤ) else 0) := by
      intro j hj
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      rcases Nat.even_or_odd j with hev | hodd
      · have hno : ¬ Odd j := Nat.not_odd_iff_even.mpr hev
        have hpow : (-1 : ℤ) ^ (j - 1) = -1 := by
          obtain ⟨r, hr⟩ := hev
          have : Odd (j - 1) := ⟨r - 1, by omega⟩
          exact Odd.neg_one_pow this
        by_cases hc : IsConsecLen N j <;> simp [hev, hno, hpow, hc]
      · have hne : ¬ Even j := Nat.not_even_iff_odd.mpr hodd
        have hpow : (-1 : ℤ) ^ (j - 1) = 1 := by
          obtain ⟨r, hr⟩ := hodd
          have : Even (j - 1) := ⟨r, by omega⟩
          exact Even.neg_one_pow this
        by_cases hc : IsConsecLen N j <;> simp [hodd, hne, hpow, hc]
    rw [sum_congr rfl h1, sum_sub_distrib, ← sum_filter, ← sum_filter]
    simp [O, E]
  rw [hsplit]
  have hcard : E.card ≤ O.card := by
    refine Finset.card_le_card_of_injOn (fun j => j / 2 ^ (v + 1)) ?_ ?_
    · intro j hj
      dsimp only [E] at hj
      rw [mem_coe, mem_filter, mem_Icc] at hj
      obtain ⟨⟨hj1, hjk⟩, hjev, hcon⟩ := hj
      have hchar := (isConsecLen_even_iff hN hu_odd hjev hj1).mp hcon
      obtain ⟨⟨d, hd⟩, hdu, hlt⟩ := hchar
      have hpow_pos : 0 < 2 ^ (v + 1) := by positivity
      have hdiv_eq : j / 2 ^ (v + 1) = d := by rw [hd, Nat.mul_div_cancel_left d hpow_pos]
      dsimp only
      rw [hdiv_eq] at hdu ⊢
      have hd_odd : Odd d := by
        by_contra hnd
        rw [Nat.not_odd_iff_even] at hnd
        obtain ⟨r, rfl⟩ := hnd
        obtain ⟨q, hq⟩ := hdu
        exact (Nat.not_even_iff_odd.mpr hu_odd) ⟨r * q, by rw [hq]; ring⟩
      have hd1 : 1 ≤ d := by obtain ⟨r, rfl⟩ := hd_odd; omega
      have hdj : d ≤ j := by rw [hd]; exact Nat.le_mul_of_pos_left d hpow_pos
      have hd_sq : d * d < 2 * N := lt_of_le_of_lt (Nat.mul_le_mul hdj hdj) hlt
      dsimp only [O]
      rw [mem_coe, mem_filter, mem_Icc]
      exact ⟨⟨hd1, le_trans hdj hjk⟩, hd_odd, (isConsecLen_odd_iff hN hu_odd hd_odd).mpr ⟨hdu, hd_sq⟩⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      dsimp only [E] at hj₁ hj₂
      rw [mem_coe, mem_filter, mem_Icc] at hj₁ hj₂
      have hd1 := ((isConsecLen_even_iff hN hu_odd hj₁.2.1 hj₁.1.1).mp hj₁.2.2).1
      have hd2 := ((isConsecLen_even_iff hN hu_odd hj₂.2.1 hj₂.1.1).mp hj₂.2.2).1
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
  omega

private lemma dyckRegion_subset_succ (m : ℕ) : dyckRegion m ⊆ dyckRegion (m + 1) := by
  intro p hp
  simp only [dyckRegion, mem_filter, mem_product, mem_range] at hp ⊢
  obtain ⟨⟨hp1, hp2⟩, ⟨i, hi⟩, h1, h2⟩ := hp
  refine ⟨⟨by omega, by omega⟩, ⟨i, by omega⟩, ?_, ?_⟩
  · exact lt_of_lt_of_le h1 (dyckBound_mono m (2 * i + 2))
  · exact lt_of_lt_of_le h2 (dyckBound_mono m (2 * i + 1))

private lemma alt_sq_step (m : ℕ) :
    (∑ j ∈ Icc 1 (2 * (m + 1)), (-1 : ℤ) ^ (j - 1) * (a235791 (m + 1) j : ℤ) ^ 2) -
      (∑ j ∈ Icc 1 (2 * m), (-1 : ℤ) ^ (j - 1) * (a235791 m j : ℤ) ^ 2) =
      (A000203 (m + 1) : ℤ) := by
  classical
  set N := m + 1
  have hN_pos : 0 < N := by omega
  set v := N.factorization 2
  set u := N / 2 ^ v
  have hpow_dvd : 2 ^ v ∣ N := Nat.ordProj_dvd N 2
  have hN : N = 2 ^ v * u := (Nat.mul_div_cancel' hpow_dvd).symm
  have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hN_pos hpow_dvd) (by positivity)
  have hu_odd : Odd u := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : N ≠ 0)
  have hext : ∑ j ∈ Icc 1 (2 * m), (-1 : ℤ) ^ (j - 1) * (a235791 m j : ℤ) ^ 2 =
      ∑ j ∈ Icc 1 (2 * N), (-1 : ℤ) ^ (j - 1) * (a235791 m j : ℤ) ^ 2 := by
    refine sum_subset (Icc_subset_Icc_right (by omega)) fun j hj hnot => ?_
    simp only [mem_Icc] at hj hnot
    have hgt : m < j := by omega
    rw [a235791_zero_of_gt m j hgt]
    simp
  rw [hext, ← sum_sub_distrib]
  have hterm : ∀ j ∈ Icc 1 (2 * N),
      (-1 : ℤ) ^ (j - 1) * (a235791 N j : ℤ) ^ 2 -
        (-1 : ℤ) ^ (j - 1) * (a235791 m j : ℤ) ^ 2 =
      if IsConsecLen N j then (-1 : ℤ) ^ (j - 1) * (2 * (a235791 N j : ℤ) - 1) else 0 := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    rw [← mul_sub, a235791_sq_diff m j hj1]
    split_ifs <;> ring
  rw [sum_congr rfl hterm, ← sum_filter]
  -- Evaluate 2 * a235791 N j - 1 when IsConsecLen N j holds: it equals 2 * N / j - j.
  have ha_val : ∀ j, IsConsecLen N j → (2 * (a235791 N j : ℤ) - 1) = ((2 * N / j : ℕ) : ℤ) - (j : ℤ) := by
    intro j ⟨hj1, t, ht, heq⟩
    have ha_eq : a235791 N j = t := by
      unfold a235791
      have hj0 : j ≠ 0 := by omega
      simp only [hj0, ite_false]
      have hsub : N - j * (j - 1) / 2 = j * t := by omega
      rw [hsub, Nat.mul_div_cancel_left t (by omega : 0 < j)]
    have h2eq : 2 * N = j * (2 * t + j - 1) := by rw [← heq, two_mul_consec j t hj1]
    have hdiv : 2 * N / j = 2 * t + j - 1 := by
      rw [h2eq, Nat.mul_div_cancel_left _ (by omega : 0 < j)]
    rw [ha_eq, hdiv]
    zify [show 1 ≤ 2 * t + j by omega]
    ring
  -- Biject (Icc 1 (2 * N)).filter (IsConsecLen N) with u.divisors.
  have hbij :
      ∑ j ∈ (Icc 1 (2 * N)).filter (fun j => IsConsecLen N j),
          (-1 : ℤ) ^ (j - 1) * (2 * (a235791 N j : ℤ) - 1) =
        ∑ d ∈ u.divisors, (((2 ^ (v + 1) * (u / d) : ℕ) : ℤ) - (d : ℤ)) := by
    refine sum_bij'
      (fun j _ => if Odd j then j else u / (j / 2 ^ (v + 1)))
      (fun d _ => if d < 2 ^ (v + 1) * (u / d) then d else 2 ^ (v + 1) * (u / d))
      ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj
      obtain ⟨⟨hj1, _⟩, hcon⟩ := hj
      rcases Nat.even_or_odd j with hjev | hjod
      · have hno : ¬ Odd j := Nat.not_odd_iff_even.mpr hjev
        rw [if_neg hno]
        have hdu := ((isConsecLen_even_iff hN hu_odd hjev hj1).mp hcon).2.1
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdu, by omega⟩
      · rw [if_pos hjod]
        have hju := ((isConsecLen_odd_iff hN hu_odd hjod).mp hcon).1
        exact Nat.mem_divisors.mpr ⟨hju, by omega⟩
    · intro d hd
      obtain ⟨hdu, _⟩ := Nat.mem_divisors.mp hd
      have hd_odd : Odd d := by
        by_contra hnd
        rw [Nat.not_odd_iff_even] at hnd
        obtain ⟨r, rfl⟩ := hnd
        obtain ⟨q, hq⟩ := hdu
        exact (Nat.not_even_iff_odd.mpr hu_odd) ⟨r * q, by rw [hq]; ring⟩
      have hd1 : 1 ≤ d := by obtain ⟨r, rfl⟩ := hd_odd; omega
      have h2N : 2 * N = 2 ^ (v + 1) * u := by rw [hN, pow_succ']; ring
      have hprod : d * (2 ^ (v + 1) * (u / d)) = 2 * N := by
        rw [h2N]; calc
          d * (2 ^ (v + 1) * (u / d)) = 2 ^ (v + 1) * (d * (u / d)) := by ring
          _ = 2 ^ (v + 1) * u := by rw [Nat.mul_div_cancel' hdu]
      have hne : d ≠ 2 ^ (v + 1) * (u / d) := by
        intro heq
        have hev : Even d := by
          rw [heq, pow_succ', mul_assoc]; exact even_two.mul_right _
        exact (Nat.not_even_iff_odd.mpr hd_odd) hev
      by_cases hlt : d < 2 ^ (v + 1) * (u / d)
      · rw [if_pos hlt]
        simp only [mem_filter, mem_Icc]
        have hsq : d * d < 2 * N := by
          rw [← hprod]; exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
        have hle : d ≤ 2 * N := by nlinarith
        exact ⟨⟨hd1, hle⟩, (isConsecLen_odd_iff hN hu_odd hd_odd).mpr ⟨hdu, hsq⟩⟩
      · rw [if_neg hlt]
        have hgt : 2 ^ (v + 1) * (u / d) < d := by omega
        set j := 2 ^ (v + 1) * (u / d)
        have hpow_pos : 0 < 2 ^ (v + 1) := by positivity
        have hud_pos : 0 < u / d := Nat.div_pos (Nat.le_of_dvd hu_pos hdu) (by omega)
        have hj1 : 1 ≤ j := Nat.mul_pos hpow_pos hud_pos
        have hjev : Even j := by dsimp [j]; rw [pow_succ', mul_assoc]; exact even_two.mul_right _
        have hsq : j * j < 2 * N := by
          rw [← hprod, mul_comm]; exact Nat.mul_lt_mul_of_pos_right hgt (by omega)
        have hle : j ≤ 2 * N := by nlinarith
        simp only [mem_filter, mem_Icc]
        refine ⟨⟨hj1, hle⟩, (isConsecLen_even_iff hN hu_odd hjev hj1).mpr ?_⟩
        refine ⟨dvd_mul_right _ _, ?_, hsq⟩
        rw [Nat.mul_div_cancel_left _ hpow_pos]
        exact Nat.div_dvd_of_dvd hdu
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj
      obtain ⟨⟨hj1, _⟩, hcon⟩ := hj
      have h2N : 2 * N = 2 ^ (v + 1) * u := by rw [hN, pow_succ']; ring
      rcases Nat.even_or_odd j with hjev | hjod
      · have hno : ¬ Odd j := Nat.not_odd_iff_even.mpr hjev
        rw [if_neg hno]
        obtain ⟨h2dvd, hdu, hlt⟩ := (isConsecLen_even_iff hN hu_odd hjev hj1).mp hcon
        set d' := j / 2 ^ (v + 1)
        have hpow_pos : 0 < 2 ^ (v + 1) := by positivity
        have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd (by omega) h2dvd) hpow_pos
        have hj_eq : j = 2 ^ (v + 1) * d' := (Nat.mul_div_cancel' h2dvd).symm
        have hdiv_inv : u / (u / d') = d' := Nat.div_div_self hdu (by omega)
        rw [hdiv_inv, ← hj_eq]
        have hgt : j < u / d' := by
          by_contra hle
          have : 2 * N = j * (u / d') := by
            rw [h2N, hj_eq]; calc
              2 ^ (v + 1) * u = 2 ^ (v + 1) * (d' * (u / d')) := by rw [Nat.mul_div_cancel' hdu]
              _ = 2 ^ (v + 1) * d' * (u / d') := by ring
          have : 2 * N ≤ j * j := by rw [this]; exact Nat.mul_le_mul_left j (by omega)
          omega
        rw [if_neg (by omega)]
      · rw [if_pos hjod]
        obtain ⟨hju, hlt⟩ := (isConsecLen_odd_iff hN hu_odd hjod).mp hcon
        have hlt' : j < 2 ^ (v + 1) * (u / j) := by
          by_contra hle
          have hprod : 2 * N = j * (2 ^ (v + 1) * (u / j)) := by
            rw [h2N]; calc
              2 ^ (v + 1) * u = 2 ^ (v + 1) * (j * (u / j)) := by rw [Nat.mul_div_cancel' hju]
              _ = j * (2 ^ (v + 1) * (u / j)) := by ring
          have : 2 * N ≤ j * j := by rw [hprod]; exact Nat.mul_le_mul_left j (by omega)
          omega
        rw [if_pos hlt']
    · intro d hd
      obtain ⟨hdu, _⟩ := Nat.mem_divisors.mp hd
      have hd_odd : Odd d := by
        by_contra hnd
        rw [Nat.not_odd_iff_even] at hnd
        obtain ⟨r, rfl⟩ := hnd
        obtain ⟨q, hq⟩ := hdu
        exact (Nat.not_even_iff_odd.mpr hu_odd) ⟨r * q, by rw [hq]; ring⟩
      by_cases hlt : d < 2 ^ (v + 1) * (u / d)
      · rw [if_pos hlt, if_pos hd_odd]
      · rw [if_neg hlt]
        have hpow_pos : 0 < 2 ^ (v + 1) := by positivity
        have hjev : Even (2 ^ (v + 1) * (u / d)) := by
          rw [pow_succ', mul_assoc]; exact even_two.mul_right _
        rw [if_neg (Nat.not_odd_iff_even.mpr hjev), Nat.mul_div_cancel_left _ hpow_pos]
        exact Nat.div_div_self hdu (by omega)
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj
      obtain ⟨⟨hj1, _⟩, hcon⟩ := hj
      rw [ha_val j hcon]
      have h2N : 2 * N = 2 ^ (v + 1) * u := by rw [hN, pow_succ']; ring
      rcases Nat.even_or_odd j with hjev | hjod
      · have hno : ¬ Odd j := Nat.not_odd_iff_even.mpr hjev
        rw [if_neg hno]
        obtain ⟨h2dvd, hdu, _⟩ := (isConsecLen_even_iff hN hu_odd hjev hj1).mp hcon
        set d' := j / 2 ^ (v + 1)
        have hpow_pos : 0 < 2 ^ (v + 1) := by positivity
        have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd (by omega) h2dvd) hpow_pos
        have hj_eq : j = 2 ^ (v + 1) * d' := (Nat.mul_div_cancel' h2dvd).symm
        have hdiv_inv : u / (u / d') = d' := Nat.div_div_self hdu (by omega)
        have h2Nj : 2 * N / j = u / d' := by
          have hmul : 2 * N = j * (u / d') := by
            rw [h2N, hj_eq]; calc
              2 ^ (v + 1) * u = 2 ^ (v + 1) * (d' * (u / d')) := by rw [Nat.mul_div_cancel' hdu]
              _ = 2 ^ (v + 1) * d' * (u / d') := by ring
          rw [hmul, Nat.mul_div_cancel_left _ (by omega : 0 < j)]
        have hpow_neg : (-1 : ℤ) ^ (j - 1) = -1 := by
          obtain ⟨r, hr⟩ := hjev
          exact Odd.neg_one_pow ⟨r - 1, by omega⟩
        rw [hpow_neg, h2Nj, hdiv_inv, ← hj_eq]
        ring
      · rw [if_pos hjod]
        obtain ⟨hju, _⟩ := (isConsecLen_odd_iff hN hu_odd hjod).mp hcon
        have h2Nj : 2 * N / j = 2 ^ (v + 1) * (u / j) := by
          have hmul : 2 * N = j * (2 ^ (v + 1) * (u / j)) := by
            rw [h2N]; calc
              2 ^ (v + 1) * u = 2 ^ (v + 1) * (j * (u / j)) := by rw [Nat.mul_div_cancel' hju]
              _ = j * (2 ^ (v + 1) * (u / j)) := by ring
          rw [hmul, Nat.mul_div_cancel_left _ (by omega : 0 < j)]
        have hpow_pos : (-1 : ℤ) ^ (j - 1) = 1 := by
          obtain ⟨r, hr⟩ := hjod
          exact Even.neg_one_pow ⟨r, by omega⟩
        rw [hpow_pos, h2Nj]
        ring
  rw [hbij, sum_sub_distrib]
  have hsum_div : ∑ d ∈ u.divisors, (u / d : ℕ) = A000203 u := by
    unfold A000203
    exact Nat.sum_div_divisors u (f := id)
  have hsum1 : ∑ d ∈ u.divisors, ((2 ^ (v + 1) * (u / d) : ℕ) : ℤ) =
      (2 ^ (v + 1) : ℤ) * (A000203 u : ℤ) := by
    simp_rw [Nat.cast_mul]
    rw [← mul_sum, ← Nat.cast_sum, hsum_div]
    push_cast
    rfl
  have hsum2 : ∑ d ∈ u.divisors, (d : ℤ) = (A000203 u : ℤ) := by
    unfold A000203
    rw [Nat.cast_sum]
  rw [hsum1, hsum2]
  -- Now (2^(v+1) - 1) * A000203 u = A000203 (2^v * u) = A000203 N.
  have hsig_mul : A000203 N = A000203 (2 ^ v) * A000203 u := by
    have hcop : Nat.Coprime (2 ^ v) u := (Nat.coprime_two_left.mpr hu_odd).pow_left v
    have h1 := ArithmeticFunction.isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime hcop
    have hA : ∀ k, A000203 k = ArithmeticFunction.sigma 1 k := fun k => by
      simp [A000203, ArithmeticFunction.sigma_apply]
    rw [hN, hA, hA, hA]
    exact h1
  have hsig_pow2 : A000203 (2 ^ v) = 2 ^ (v + 1) - 1 := by
    unfold A000203
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hgeom : (∑ i ∈ range (v + 1), 2 ^ i) + 1 = 2 ^ (v + 1) := by
      induction v with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, pow_succ]
        omega
    omega
  rw [hsig_mul, hsig_pow2]
  have hpow_ge1 : 1 ≤ 2 ^ (v + 1) := Nat.one_le_pow (v + 1) 2 (by omega)
  push_cast [Nat.cast_sub hpow_ge1]
  ring

private lemma alt_sq_eq_A024916 (m : ℕ) :
    (∑ j ∈ Icc 1 (2 * m), (-1 : ℤ) ^ (j - 1) * (a235791 m j : ℤ) ^ 2) = (A024916 m : ℤ) := by
  induction m with
  | zero => simp [A024916]
  | succ m ih =>
    have hstep := alt_sq_step m
    have hA : A024916 (m + 1) = A024916 m + A000203 (m + 1) := by
      unfold A024916
      rw [← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc,
        sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
    rw [hA]
    push_cast
    linarith

/-- Recursive alternating-square region for a nonincreasing sequence `f : ℕ → ℕ`. -/
private def regionOf (f : ℕ → ℕ) (lo : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => ∅
  | N + 1 =>
      ((Ico lo (lo + f 1) ×ˢ Ico lo (lo + f 1)) \
        (Ico (lo + f 1 - f 2) (lo + f 1) ×ˢ Ico (lo + f 1 - f 2) (lo + f 1))) ∪
      regionOf (fun k => f (k + 2)) (lo + f 1 - f 2) N

private lemma regionOf_subset (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ k → f (k + 1) ≤ f k) :
    ∀ (N lo : ℕ), regionOf f lo N ⊆ Ico lo (lo + f 1) ×ˢ Ico lo (lo + f 1)
  | 0, _ => empty_subset _
  | N + 1, lo => by
    unfold regionOf
    refine union_subset sdiff_subset ?_
    have hf21 : f 2 ≤ f 1 := hf 1 (le_refl 1)
    have hf32 : f (1 + 2) ≤ f 2 := hf 2 (by omega)
    have ih := regionOf_subset (fun k => f (k + 2)) (fun k hk => hf (k + 2) (by omega))
      N (lo + f 1 - f 2)
    refine Subset.trans ih ?_
    intro p hp
    simp only [mem_product, mem_Ico] at hp ⊢
    omega

private lemma regionOf_card (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ k → f (k + 1) ≤ f k) :
    ∀ (N lo : ℕ), ((regionOf f lo N).card : ℤ) =
      ∑ j ∈ Icc 1 (2 * N), (-1 : ℤ) ^ (j - 1) * (f j : ℤ) ^ 2
  | 0, _ => by simp [regionOf]
  | N + 1, lo => by
    unfold regionOf
    have hf21 : f 2 ≤ f 1 := hf 1 (le_refl 1)
    have hf32 : f (1 + 2) ≤ f 2 := hf 2 (by omega)
    set A := Ico lo (lo + f 1) ×ˢ Ico lo (lo + f 1)
    set B := Ico (lo + f 1 - f 2) (lo + f 1) ×ˢ Ico (lo + f 1 - f 2) (lo + f 1)
    set R := regionOf (fun k => f (k + 2)) (lo + f 1 - f 2) N
    have hBA : B ⊆ A := by
      intro p hp
      simp only [A, B, mem_product, mem_Ico] at hp ⊢
      omega
    have hRB : R ⊆ B := by
      have ih := regionOf_subset (fun k => f (k + 2)) (fun k hk => hf (k + 2) (by omega))
        N (lo + f 1 - f 2)
      refine Subset.trans ih ?_
      intro p hp
      simp only [B, mem_product, mem_Ico] at hp ⊢
      omega
    have hdisj : Disjoint (A \ B) R :=
      Disjoint.mono_right hRB disjoint_sdiff_self_left
    rw [card_union_of_disjoint hdisj, card_sdiff, inter_eq_left.mpr hBA]
    have hAcard : A.card = f 1 ^ 2 := by
      simp [A, Nat.card_Ico, sq]
    have hBcard : B.card = f 2 ^ 2 := by
      simp only [B, card_product, Nat.card_Ico, sq]
      congr 1 <;> omega
    have hle : B.card ≤ A.card := card_le_card hBA
    have hih := regionOf_card (fun k => f (k + 2)) (fun k hk => hf (k + 2) (by omega))
      N (lo + f 1 - f 2)
    push_cast [Nat.cast_sub hle]
    rw [hAcard, hBcard, hih]
    push_cast
    have hsplit : ∑ j ∈ Icc 1 (2 * (N + 1)), (-1 : ℤ) ^ (j - 1) * (f j : ℤ) ^ 2 =
        ((f 1 : ℤ) ^ 2 - (f 2 : ℤ) ^ 2) +
          ∑ j ∈ Icc 1 (2 * N), (-1 : ℤ) ^ (j - 1) * (f (j + 2) : ℤ) ^ 2 := by
      have h1 : Icc 1 (2 * (N + 1)) = insert 1 (insert 2 (Icc 3 (2 * (N + 1)))) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp), sum_insert (by simp)]
      have hshift :
          ∑ j ∈ Icc 3 (2 * (N + 1)), (-1 : ℤ) ^ (j - 1) * (f j : ℤ) ^ 2 =
            ∑ j ∈ Icc 1 (2 * N), (-1 : ℤ) ^ (j - 1) * (f (j + 2) : ℤ) ^ 2 := by
        refine sum_bij' (fun j _ => j - 2) (fun j _ => j + 2) ?_ ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_Icc] at hj ⊢; omega
        · intro j hj; simp only [mem_Icc] at hj ⊢; omega
        · intro j hj; simp only [mem_Icc] at hj; omega
        · intro j _; omega
        · intro j hj
          simp only [mem_Icc] at hj
          have hpow : (-1 : ℤ) ^ (j - 1) = (-1 : ℤ) ^ (j - 2 - 1) := by
            rw [show j - 1 = (j - 2 - 1) + 2 by omega, pow_add]
            norm_num
          rw [hpow, show j - 2 + 2 = j by omega]
      rw [hshift]
      norm_num
      ring
    linarith

private lemma alt_sum_le_first (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ k → f (k + 1) ≤ f k) :
    ∀ k : ℕ, ∑ j ∈ Icc 1 (2 * k + 1), (-1 : ℤ) ^ (j - 1) * (f j : ℤ) ≤ (f 1 : ℤ)
  | 0 => by simp
  | k + 1 => by
    have ih := alt_sum_le_first f hf k
    have h1 : Icc 1 (2 * (k + 1) + 1) =
        insert (2 * k + 3) (insert (2 * k + 2) (Icc 1 (2 * k + 1))) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h1, sum_insert (by simp only [mem_Icc, mem_insert]; omega),
      sum_insert (by simp only [mem_Icc]; omega)]
    have hle : (f (2 * k + 3) : ℤ) ≤ (f (2 * k + 2) : ℤ) := by
      exact_mod_cast hf (2 * k + 2) (by omega)
    have hp1 : (-1 : ℤ) ^ (2 * k + 3 - 1) = 1 :=
      Even.neg_one_pow ⟨k + 1, by omega⟩
    have hp2 : (-1 : ℤ) ^ (2 * k + 2 - 1) = -1 :=
      Odd.neg_one_pow ⟨k, by omega⟩
    rw [hp1, hp2]
    linarith

private lemma mem_regionOf_iff (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ k → f (k + 1) ≤ f k) :
    ∀ (N lo : ℕ) (p : ℕ × ℕ),
      p ∈ regionOf f lo N ↔
        lo ≤ min p.1 p.2 ∧
        ∃ i ∈ range N,
          ((min p.1 p.2 : ℕ) : ℤ) < (lo : ℤ) + ∑ j ∈ Icc 1 (2 * i + 2), (-1 : ℤ) ^ (j - 1) * (f j : ℤ) ∧
          ((max p.1 p.2 : ℕ) : ℤ) < (lo : ℤ) + ∑ j ∈ Icc 1 (2 * i + 1), (-1 : ℤ) ^ (j - 1) * (f j : ℤ)
  | 0, _, _ => by simp [regionOf]
  | N + 1, lo, p => by
    unfold regionOf
    have hf21 : f 2 ≤ f 1 := hf 1 (le_refl 1)
    have hS1 : (lo : ℤ) + ∑ j ∈ Icc 1 1, (-1 : ℤ) ^ (j - 1) * (f j : ℤ) = (lo + f 1 : ℕ) := by
      simp
    have hS2 : (lo : ℤ) + ∑ j ∈ Icc 1 2, (-1 : ℤ) ^ (j - 1) * (f j : ℤ) = (lo + f 1 - f 2 : ℕ) := by
      have h12 : Icc 1 2 = {1, 2} := by decide
      rw [h12, sum_pair (by decide)]
      norm_num
      omega
    have hshift : ∀ k : ℕ,
        (lo : ℤ) + ∑ j ∈ Icc 1 (k + 2), (-1 : ℤ) ^ (j - 1) * (f j : ℤ) =
          ((lo + f 1 - f 2 : ℕ) : ℤ) +
            ∑ j ∈ Icc 1 k, (-1 : ℤ) ^ (j - 1) * (f (j + 2) : ℤ) := by
      intro k
      have h1 : Icc 1 (k + 2) = insert 1 (insert 2 (Icc 3 (k + 2))) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp), sum_insert (by simp)]
      have h2 : ∑ j ∈ Icc 3 (k + 2), (-1 : ℤ) ^ (j - 1) * (f j : ℤ) =
          ∑ j ∈ Icc 1 k, (-1 : ℤ) ^ (j - 1) * (f (j + 2) : ℤ) := by
        refine sum_bij' (fun j _ => j - 2) (fun j _ => j + 2) ?_ ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_Icc] at hj ⊢; omega
        · intro j hj; simp only [mem_Icc] at hj ⊢; omega
        · intro j hj; simp only [mem_Icc] at hj; omega
        · intro j _; omega
        · intro j hj
          simp only [mem_Icc] at hj
          have hpow : (-1 : ℤ) ^ (j - 1) = (-1 : ℤ) ^ (j - 2 - 1) := by
            rw [show j - 1 = (j - 2 - 1) + 2 by omega, pow_add]; norm_num
          rw [hpow, show j - 2 + 2 = j by omega]
      rw [h2]
      norm_num
      omega
    have hih := mem_regionOf_iff (fun k => f (k + 2)) (fun k hk => hf (k + 2) (by omega))
      N (lo + f 1 - f 2) p
    rw [mem_union, hih]
    have hsdiff : p ∈ (Ico lo (lo + f 1) ×ˢ Ico lo (lo + f 1)) \
        (Ico (lo + f 1 - f 2) (lo + f 1) ×ˢ Ico (lo + f 1 - f 2) (lo + f 1)) ↔
        lo ≤ min p.1 p.2 ∧ min p.1 p.2 < lo + f 1 - f 2 ∧ max p.1 p.2 < lo + f 1 := by
      simp only [mem_sdiff, mem_product, mem_Ico]
      omega
    rw [hsdiff]
    constructor
    · rintro (⟨hlo, hmin, hmax⟩ | ⟨hlo2, i, hi, h1, h2⟩)
      · refine ⟨hlo, 0, mem_range.mpr (by omega), ?_, ?_⟩
        · simp only [mul_zero, zero_add, hS2]; exact_mod_cast hmin
        · simp only [mul_zero, zero_add, hS1]; exact_mod_cast hmax
      · refine ⟨le_trans (Nat.le_sub_of_add_le (Nat.add_le_add_left hf21 lo)) hlo2, i + 1,
            mem_range.mpr (by have := mem_range.mp hi; omega), ?_, ?_⟩
        · rw [show 2 * (i + 1) + 2 = (2 * i + 2) + 2 by omega, hshift]; exact h1
        · rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, hshift]; exact h2
    · rintro ⟨hlo, i, hi, h1, h2⟩
      cases i with
      | zero =>
        left
        simp only [mul_zero, zero_add, hS2] at h1
        simp only [mul_zero, zero_add, hS1] at h2
        exact ⟨hlo, by exact_mod_cast h1, by exact_mod_cast h2⟩
      | succ i =>
        by_cases hmin : min p.1 p.2 < lo + f 1 - f 2
        · left
          have hle1 := alt_sum_le_first f hf (i + 1)
          have hmax : ((max p.1 p.2 : ℕ) : ℤ) < ((lo + f 1 : ℕ) : ℤ) := by
            rw [Nat.cast_add]; linarith
          exact ⟨hlo, hmin, by exact_mod_cast hmax⟩
        · right
          refine ⟨by omega, i, mem_range.mpr (by have := mem_range.mp hi; omega), ?_, ?_⟩
          · rw [show 2 * (i + 1) + 2 = (2 * i + 2) + 2 by omega, hshift] at h1; exact h1
          · rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, hshift] at h2; exact h2

private lemma dyckRegion_eq_regionOf (m : ℕ) :
    dyckRegion m = regionOf (a235791 m) 0 (m + 1) := by
  ext p
  rw [mem_regionOf_iff (a235791 m) (a235791_antitone m) (m + 1) 0 p]
  unfold dyckRegion dyckBound
  rw [mem_filter, mem_product, mem_range, mem_range]
  simp only [Nat.zero_le, true_and, Nat.cast_zero, zero_add, mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi⟩, h1, h2⟩
    exact ⟨i, hi, h1, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    have hle := alt_sum_le_first (a235791 m) (a235791_antitone m) i
    rw [a235791_one] at hle
    have hmax : max p.1 p.2 < m := by
      have : ((max p.1 p.2 : ℕ) : ℤ) < (m : ℤ) := lt_of_lt_of_le h2 hle
      exact_mod_cast this
    exact ⟨⟨by omega, by omega⟩, ⟨i, hi⟩, h1, h2⟩

private lemma dyckRegion_card (m : ℕ) : (dyckRegion m).card = A024916 m := by
  have h1 : ((dyckRegion m).card : ℤ) =
      ∑ j ∈ Icc 1 (2 * (m + 1)), (-1 : ℤ) ^ (j - 1) * (a235791 m j : ℤ) ^ 2 := by
    rw [dyckRegion_eq_regionOf m]
    exact regionOf_card (a235791 m) (a235791_antitone m) (m + 1) 0
  have h2 : ∑ j ∈ Icc 1 (2 * (m + 1)), (-1 : ℤ) ^ (j - 1) * (a235791 m j : ℤ) ^ 2 =
      ∑ j ∈ Icc 1 (2 * m), (-1 : ℤ) ^ (j - 1) * (a235791 m j : ℤ) ^ 2 := by
    symm
    refine sum_subset (Icc_subset_Icc_right (by omega)) fun j hj hnot => ?_
    simp only [mem_Icc] at hj hnot
    rw [a235791_zero_of_gt m j (by omega)]
    simp
  rw [h2, alt_sq_eq_A024916 m] at h1
  exact_mod_cast h1

private lemma terrace_props (m : ℕ) (hm : 1 ≤ m) :
    dyckRegion (m - 1) ⊆ dyckRegion m ∧ (terrace m).card = A000203 m := by
  have hsub : dyckRegion (m - 1) ⊆ dyckRegion m := by
    have h := dyckRegion_subset_succ (m - 1)
    rwa [Nat.sub_add_cancel hm] at h
  refine ⟨hsub, ?_⟩
  unfold terrace
  rw [card_sdiff, inter_eq_left.mpr hsub, dyckRegion_card m, dyckRegion_card (m - 1)]
  unfold A024916
  have h1 : m = (m - 1) + 1 := by omega
  conv_lhs => arg 1; rw [h1, ← Ico_add_one_right_eq_Icc, sum_Ico_succ_top (by omega : 1 ≤ (m - 1) + 1)]
  rw [Ico_add_one_right_eq_Icc, ← h1]
  omega

private lemma terraceLevel_sub (k : ℕ) (hk : 1 ≤ k) :
    terraceLevel k - terraceLevel (k - 1) = A000041 (k - 1) := by
  unfold terraceLevel
  have h1 : k = (k - 1) + 1 := by omega
  conv_lhs => arg 1; rw [h1, sum_range_succ]
  omega

private lemma terraceLevel_mono {a b : ℕ} (hab : a ≤ b) : terraceLevel a ≤ terraceLevel b := by
  unfold terraceLevel
  exact sum_le_sum_of_subset (range_mono hab)

private lemma towerBlock_card (n k : ℕ) (hk : 1 ≤ k) (_hkn : k ≤ n) :
    (towerBlock n k).card = T n k := by
  unfold towerBlock T
  rw [card_product, dyckRegion_card, Nat.card_Ico, terraceLevel_sub k hk]

private lemma total_terrace_area (n : ℕ) (_hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, (terrace (n - k + 1)).card) = (dyckRegion n).card ∧
      (dyckRegion n).card = A024916 n := by
  have hcard : (dyckRegion n).card = A024916 n := dyckRegion_card n
  refine ⟨?_, hcard⟩
  rw [hcard]
  have h1 : ∑ k ∈ Icc 1 n, (terrace (n - k + 1)).card =
      ∑ k ∈ Icc 1 n, A000203 (n - k + 1) := by
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_Icc] at hk
    exact (terrace_props (n - k + 1) (by omega)).2
  rw [h1]
  unfold A024916
  refine sum_bij' (fun k _ => n - k + 1) (fun i _ => n - i + 1) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_Icc] <;> intros <;> first | omega | rfl | trivial

private lemma tower_card (n : ℕ) (_hn : 1 ≤ n) : (tower n).card = A182738 n := by
  unfold tower
  have hdisj : Set.PairwiseDisjoint (Icc 1 n : Set ℕ) (towerBlock n) := by
    intro a ha b hb hab
    simp only [mem_coe, mem_Icc] at ha hb
    change Disjoint (towerBlock n a) (towerBlock n b)
    rw [Finset.disjoint_left]
    intro p hpa hpb
    simp only [towerBlock, mem_product, mem_Ico] at hpa hpb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : terraceLevel a ≤ terraceLevel (b - 1) := terraceLevel_mono (by omega)
      omega
    · have hle : terraceLevel b ≤ terraceLevel (a - 1) := terraceLevel_mono (by omega)
      omega
  rw [card_biUnion hdisj]
  have hsum : ∑ k ∈ Icc 1 n, (towerBlock n k).card = ∑ k ∈ Icc 1 n, T n k := by
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_Icc] at hk
    exact towerBlock_card n k hk.1 hk.2
  rw [hsum, row_sum_eq]

end OMA.S_oeis_a340527_c2

open Finset OMA.S_oeis_a340527_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340527_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k hk hkn
    simp [entry hk hkn, block, List.sum_replicate, term]
  · intro n _
    exact row_sum_eq n
  · exact terrace_props
  · exact towerBlock_card
  · exact total_terrace_area
  · exact tower_card
