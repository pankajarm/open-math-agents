import OMAStatements.S_oeis_a089588_c2
import Mathlib

/-!
Refutation of "A089587(n) = 2 only when n is a Fermat number": A089587(22697) = 2, and 22697 is prime,
22697 - 1 = 2^3 * 2837 with 2837 prime, so 22697 is not a Fermat number.

Idea. Put p = 22697, d = 2837. For 0 < k < p the descent count c(k) of the powers of k is:
* if k^d is not 1 mod p, then some power k^t is -1 mod p (t = d, 2d or 4d); the map m -> m + t turns every
  descent into an ascent, so c(k) <= (p-1)/2 = 11348;
* if k^d = 1 mod p (k in the subgroup H of order d), then c(k) = 8 N(k), N(k) the number of descents in one
  period. From p [b < a] = a - b + ((b - a) mod p) one gets p N(k) = sum over x in H of ((k-1) k x mod p)
  = W((k-1)k), and W(c) only depends on the coset cH. The eight coset sums are checked by the kernel:
  all are <= 1460 p, and W(1) = 1460 p. Since 2 is in H and (2-1)*2 = 2 is in the coset of 1, c(2) = 11680,
  and c(k) <= 11680 for every k; c(1) = 0, so the smallest maximizer is 2.
The periodic counting lemma is the one also used in the proof of oeis-a089587 on main.
-/

namespace A089588c2

open Finset OMA.S_oeis_a089588_c2

/-- Indicator of a descent at m = i + 1. -/
def D (k i : ℕ) : ℕ := if k ^ (i + 2) % 22697 < k ^ (i + 1) % 22697 then 1 else 0

theorem descCount_eq (k : ℕ) : descCount 22697 k = ∑ i ∈ range 22696, D k i := by
  rw [descCount, card_filter,
    show Icc 1 (22697 - 1) = Ico 1 22697 by ext; simp only [mem_Icc, mem_Ico]; omega,
    sum_Ico_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp only [D, add_comm 1 i, add_assoc]

theorem D_add (k d : ℕ) (hd : k ^ d % 22697 = 1) (i : ℕ) : D k (d + i) = D k i := by
  have e (j : ℕ) : k ^ (d + j) % 22697 = k ^ j % 22697 := by
    rw [pow_add, Nat.mul_mod, hd, one_mul, Nat.mod_mod]
  simp only [D, add_assoc, e]

theorem sum_period (k d : ℕ) (hd : k ^ d % 22697 = 1) (b : ℕ) :
    ∑ i ∈ range (b * d), D k i = b * ∑ i ∈ range d, D k i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show (b + 1) * d = d + b * d by ring, sum_range_add]
    simp only [D_add k d hd, ih]; ring

theorem prime_p : Nat.Prime 22697 := by norm_num

/-- Elements with a power equal to -1: at most half of the steps descend. -/
theorem even_case (k t b : ℕ) (hk0 : 0 < k) (hk : k < 22697)
    (ht : k ^ t % 22697 = 22696) (hb : b * (2 * t) = 22696) : descCount 22697 k ≤ 11348 := by
  have h2 : k ^ (2 * t) % 22697 = 1 := by
    rw [two_mul, pow_add, Nat.mul_mod, ht]
  have hne (j : ℕ) : k ^ j % 22697 ≠ 0 := by
    intro h
    have h1 := prime_p.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    have h3 := Nat.le_of_dvd hk0 h1
    omega
  have hneg (j : ℕ) : k ^ (t + j) % 22697 = 22697 - k ^ j % 22697 := by
    have h1 := hne j
    have h3 := Nat.mod_lt (k ^ j) (show 22697 > 0 by norm_num)
    rw [pow_add, Nat.mul_mod, ht]
    omega
  have hpair (i : ℕ) : D k i + D k (t + i) ≤ 1 := by
    have h1 := hne (i + 1)
    have h3 := hne (i + 2)
    have h4 := Nat.mod_lt (k ^ (i + 1)) (show 22697 > 0 by norm_num)
    have h5 := Nat.mod_lt (k ^ (i + 2)) (show 22697 > 0 by norm_num)
    simp only [D, add_assoc, hneg]
    split_ifs <;> omega
  have hsum : ∑ i ∈ range (2 * t), D k i ≤ t := by
    rw [two_mul, sum_range_add, ← sum_add_distrib]
    calc ∑ i ∈ range t, (D k i + D k (t + i)) ≤ ∑ i ∈ range t, 1 := sum_le_sum fun i _ => hpair i
      _ = t := by simp
  rw [descCount_eq, ← hb, sum_period k (2 * t) h2 b]
  have h6 : b * (2 * t) = 2 * (b * t) := by ring
  calc b * ∑ i ∈ range (2 * t), D k i ≤ b * t := Nat.mul_le_mul_left b hsum
    _ ≤ 11348 := by omega

/-- The subgroup of order 2837 (as residues). -/
def H : Finset ℕ := (range 22697).filter (fun x => x ^ 2837 % 22697 = 1)

/-- Sum of the residues of the coset c H. -/
def W (c : ℕ) : ℕ := ∑ x ∈ H, c * x % 22697

theorem mem_H {x : ℕ} : x ∈ H ↔ x < 22697 ∧ x ^ 2837 % 22697 = 1 := by simp [H]

theorem card_H : H.card = 2837 := by decide +kernel

theorem W_vals : W 1 = 33137620 ∧ W 3 ≤ 33137620 ∧ W 9 ≤ 33137620 ∧ W 23 ≤ 33137620 ∧
    W 11 ≤ 33137620 ∧ W 33 ≤ 33137620 ∧ W 97 ≤ 33137620 ∧ W 29 ≤ 33137620 := by decide +kernel

theorem W_mod (c : ℕ) : W (c % 22697) = W c :=
  sum_congr rfl fun x _ => by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem W_mul (r y : ℕ) (hy : y ^ 2837 % 22697 = 1) : W (r * y) = W r := by
  unfold W
  refine sum_nbij' (fun x => y * x % 22697) (fun x => y ^ 2836 * x % 22697) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_H] at hx ⊢
    refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
    rw [← Nat.pow_mod, mul_pow, Nat.mul_mod, hy, hx.2]
  · intro x hx
    rw [mem_H] at hx ⊢
    refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
    rw [← Nat.pow_mod, mul_pow, ← pow_mul, mul_comm 2836 2837, pow_mul, Nat.mul_mod,
      Nat.pow_mod (y ^ 2837), hy, hx.2]
    simp
  · intro x hx
    rw [mem_H] at hx
    show y ^ 2836 * (y * x % 22697) % 22697 = x
    rw [Nat.mul_mod_mod, show y ^ 2836 * (y * x) = y ^ 2837 * x by ring, Nat.mul_mod, hy, one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt hx.1]
  · intro x hx
    rw [mem_H] at hx
    show y * (y ^ 2836 * x % 22697) % 22697 = x
    rw [Nat.mul_mod_mod, show y * (y ^ 2836 * x) = y ^ 2837 * x by ring, Nat.mul_mod, hy, one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt hx.1]
  · intro x _
    show r * y * x % 22697 = r * (y * x % 22697) % 22697
    rw [Nat.mul_mod_mod, mul_assoc]

/-- For k in H, k ≠ 1, the powers k^0, ..., k^2836 run through H exactly once. -/
theorem orbit_sum (k : ℕ) (hk1 : 1 < k) (hk : k < 22697) (hH : k ^ 2837 % 22697 = 1) (f : ℕ → ℕ) :
    ∑ i ∈ range 2837, f (k ^ i % 22697) = ∑ x ∈ H, f x := by
  have : Fact (Nat.Prime 2837) := ⟨by norm_num⟩
  have h1 : ((k : ℕ) : ZMod 22697) ^ 2837 = 1 := by
    have h : ((k ^ 2837 : ℕ) : ZMod 22697) = ((1 : ℕ) : ZMod 22697) := by
      rw [ZMod.natCast_eq_natCast_iff', hH]
    simpa using h
  have h2 : ((k : ℕ) : ZMod 22697) ≠ 1 := by
    intro h
    have h' : ((k : ℕ) : ZMod 22697) = ((1 : ℕ) : ZMod 22697) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk] at h'
    norm_num at h'
    omega
  have ho : orderOf ((k : ℕ) : ZMod 22697) = 2837 := orderOf_eq_prime h1 h2
  have hinj : Set.InjOn (fun i => k ^ i % 22697) (range 2837) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    have h : ((k : ℕ) : ZMod 22697) ^ i = ((k : ℕ) : ZMod 22697) ^ j := by
      have h' : ((k ^ i : ℕ) : ZMod 22697) = ((k ^ j : ℕ) : ZMod 22697) := by
        rw [ZMod.natCast_eq_natCast_iff']; exact hij
      simpa using h'
    exact pow_injOn_Iio_orderOf (by rw [ho]; exact hi) (by rw [ho]; exact hj) h
  have himg : (range 2837).image (fun i => k ^ i % 22697) = H := by
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_image, mem_range] at hx
      obtain ⟨i, _, rfl⟩ := hx
      rw [mem_H]
      refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
      rw [← Nat.pow_mod, ← pow_mul, mul_comm, pow_mul, Nat.pow_mod, hH]
      simp
    · rw [card_image_of_injOn hinj, card_range, card_H]
  rw [← himg, sum_image hinj]

theorem saw (k a : ℕ) (hk1 : 1 ≤ k) (ha : a < 22697) :
    22697 * (if k * a % 22697 < a then 1 else 0) + k * a % 22697 = a + (k - 1) * a % 22697 := by
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show (c + 1) * a = c * a + a by ring]
  generalize c * a = u
  split_ifs <;> omega

/-- For k in H, k ≠ 1: p times the number of descents in one period is a coset sum. -/
theorem period_sum (k : ℕ) (hk1 : 1 < k) (hk : k < 22697) (hH : k ^ 2837 % 22697 = 1) :
    22697 * ∑ i ∈ range 2837, D k i = W ((k - 1) * k) := by
  have hstep (i : ℕ) : 22697 * D k i + k ^ (i + 2) % 22697 =
      k ^ (i + 1) % 22697 + (k - 1) * k * (k ^ i % 22697) % 22697 := by
    have h := saw k (k ^ (i + 1) % 22697) (by omega) (Nat.mod_lt _ (by norm_num))
    rw [Nat.mul_mod_mod, ← pow_succ', Nat.mul_mod_mod] at h
    rw [D, h, Nat.mul_mod_mod, mul_assoc, ← pow_succ']
  have hs := Finset.sum_congr (rfl : range 2837 = range 2837) fun i _ => hstep i
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hs
  have hshift : ∑ i ∈ range 2837, k ^ (i + 2) % 22697 = ∑ i ∈ range 2837, k ^ (i + 1) % 22697 := by
    have e1 := sum_range_succ (fun i => k ^ (i + 1) % 22697) 2837
    have e2 := sum_range_succ' (fun i => k ^ (i + 1) % 22697) 2837
    have e3 : k ^ (2837 + 1) % 22697 = k ^ (0 + 1) % 22697 := by
      rw [pow_add, Nat.mul_mod, hH, one_mul, Nat.mod_mod]
    simp only [add_assoc] at e2
    norm_num at e1 e2 e3 ⊢
    omega
  have horb := orbit_sum k hk1 hk hH (fun x => (k - 1) * k * x % 22697)
  unfold W
  rw [← horb]
  omega

/-- Every k in H other than 1 has (k-1) k in one of eight cosets r H (s is the inverse of r). -/
def cosetOK (k : ℕ) : Bool :=
  [(1, 1), (3, 7566), (9, 2522), (23, 5921), (11, 16507), (33, 13068), (97, 234), (29, 2348)].any
    fun rs : ℕ × ℕ => decide (((k - 1) * k * rs.2 % 22697) ^ 2837 % 22697 = 1)

/-- `allBelow P n` checks `P k` for every k < n (a loop the kernel can run without deep recursion). -/
def allBelow (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => P n && allBelow P n

theorem allBelow_spec (P : ℕ → Bool) : ∀ n, allBelow P n = true → ∀ k < n, P k = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    rw [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | h1
    · exact ih h.2 k h1
    · rw [h1]; exact h.1

theorem coset_chk : allBelow
    (fun k => decide (k ^ 2837 % 22697 = 1 → k ≤ 1 ∨ cosetOK k = true)) 22697 = true := by
  decide +kernel

theorem coset_all (k : ℕ) (hk : k ∈ range 22697) :
    k ^ 2837 % 22697 = 1 → k ≤ 1 ∨ cosetOK k = true :=
  of_decide_eq_true (allBelow_spec _ _ coset_chk k (mem_range.1 hk))

theorem even_chk : allBelow
    (fun k => decide (k = 0 ∨ k ^ 2837 % 22697 = 1 ∨ k ^ 2837 % 22697 = 22696 ∨
      (k ^ 2837 % 22697) ^ 2 % 22697 = 22696 ∨ (k ^ 2837 % 22697) ^ 4 % 22697 = 22696)) 22697 = true := by
  decide +kernel

theorem even_all (k : ℕ) (hk : k ∈ range 22697) :
    k = 0 ∨ k ^ 2837 % 22697 = 1 ∨ k ^ 2837 % 22697 = 22696 ∨
      (k ^ 2837 % 22697) ^ 2 % 22697 = 22696 ∨ (k ^ 2837 % 22697) ^ 4 % 22697 = 22696 :=
  of_decide_eq_true (allBelow_spec _ _ even_chk k (mem_range.1 hk))

theorem W_le (r s c : ℕ) (hrs : r * s % 22697 = 1) (hW : W r ≤ 33137620)
    (hc : (c * s % 22697) ^ 2837 % 22697 = 1) : W c ≤ 33137620 := by
  have h1 : W (r * (c * s % 22697)) = W r := W_mul r _ hc
  have h2 : r * (c * s % 22697) % 22697 = c % 22697 := by
    rw [Nat.mul_mod_mod, show r * (c * s) = r * s * c by ring, Nat.mul_mod, hrs, one_mul, Nat.mod_mod]
  rw [← W_mod c, ← h2, W_mod, h1]
  exact hW

theorem H_case (k : ℕ) (hk1 : 1 < k) (hk : k < 22697) (hH : k ^ 2837 % 22697 = 1) :
    descCount 22697 k ≤ 11680 := by
  have hW : W ((k - 1) * k) ≤ 33137620 := by
    rcases coset_all k (mem_range.2 hk) hH with h | h
    · omega
    · obtain ⟨w1, w3, w9, w23, w11, w33, w97, w29⟩ := W_vals
      simp only [cosetOK, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        decide_eq_true_eq] at h
      rcases h with h | h | h | h | h | h | h | h
      · exact W_le 1 1 _ (by norm_num) w1.le h
      · exact W_le 3 7566 _ (by norm_num) w3 h
      · exact W_le 9 2522 _ (by norm_num) w9 h
      · exact W_le 23 5921 _ (by norm_num) w23 h
      · exact W_le 11 16507 _ (by norm_num) w11 h
      · exact W_le 33 13068 _ (by norm_num) w33 h
      · exact W_le 97 234 _ (by norm_num) w97 h
      · exact W_le 29 2348 _ (by norm_num) w29 h
  have hp := period_sum k hk1 hk hH
  rw [descCount_eq, show 22696 = 8 * 2837 by norm_num, sum_period k 2837 hH 8]
  omega

theorem count_two : descCount 22697 2 = 11680 := by
  have hH : 2 ^ 2837 % 22697 = 1 := by decide +kernel
  have hp := period_sum 2 (by norm_num) (by norm_num) hH
  have hW : W ((2 - 1) * 2) = 33137620 := by
    have h := W_mul 1 2 hH
    rw [show (2 - 1) * 2 = 1 * 2 by norm_num, h]
    exact W_vals.1
  rw [descCount_eq, show 22696 = 8 * 2837 by norm_num, sum_period 2 2837 hH 8]
  omega

theorem count_le (k : ℕ) (hk0 : 0 < k) (hk : k < 22697) : descCount 22697 k ≤ 11680 := by
  rcases even_all k (mem_range.2 hk) with h | h | h | h | h
  · omega
  · rcases Nat.lt_or_ge 1 k with h1 | h1
    · exact H_case k h1 hk h
    · have hk' : k = 1 := by omega
      subst hk'
      rw [descCount_eq]
      simp [D]
  · exact (even_case k 2837 4 hk0 hk h (by norm_num)).trans (by norm_num)
  · refine (even_case k 5674 2 hk0 hk ?_ (by norm_num)).trans (by norm_num)
    rw [show 5674 = 2837 * 2 by norm_num, pow_mul, Nat.pow_mod]; exact h
  · refine (even_case k 11348 1 hk0 hk ?_ (by norm_num)).trans (by norm_num)
    rw [show 11348 = 2837 * 4 by norm_num, pow_mul, Nat.pow_mod]; exact h

theorem count_one : descCount 22697 1 = 0 := by
  rw [descCount_eq]; simp [D]

theorem untopD_min_eq (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) (hle : ∀ k ∈ s, a ≤ k) :
    s.min.untopD 0 = a := by
  have h : s.min = ((a : ℕ) : WithTop ℕ) :=
    le_antisymm (Finset.min_le ha) (Finset.le_min fun k hk => WithTop.coe_le_coe.2 (hle k hk))
  rw [h]
  rfl

theorem value : A089587 22697 = 2 := by
  unfold A089587
  rw [if_neg (by norm_num), if_neg (by norm_num)]
  apply untopD_min_eq
  · rw [mem_filter]
    refine ⟨by simp, fun j hj hj0 => ?_⟩
    rw [count_two]
    exact count_le j hj0 hj
  · intro k hk
    rw [mem_filter, mem_Ico] at hk
    have h2 := hk.2 2 (by norm_num) (by norm_num)
    rw [count_two] at h2
    have hk1 : k ≠ 1 := by
      rintro rfl
      rw [count_one] at h2
      omega
    omega

theorem not_fermat : ¬ ∃ j : ℕ, 22697 = 2 ^ 2 ^ j + 1 := by
  rintro ⟨j, hj⟩
  rcases Nat.lt_or_ge j 4 with h | h
  · interval_cases j <;> norm_num at hj
  · have h1 : 2 ^ 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
    have h2 : 2 ^ 2 ^ 4 ≤ 2 ^ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h1
    norm_num at h2
    omega

end A089588c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a089588_c2.main) := by
  intro h
  exact A089588c2.not_fermat (h 22697 (by norm_num) A089588c2.value)
