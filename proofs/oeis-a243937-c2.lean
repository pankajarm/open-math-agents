import OMAStatements.S_oeis_a243937_c2
import Mathlib

/-
Route. Parts 1 to 5 are the result of the earlier edition oeis-a243937: the block Old below is the
upstream proof of that edition (statement and first proof by xor2k, pull requests 39282 and
39291; the version copied here is the shorter one of 1-13rm0d, pull request 223263, after
jeanibarz, pull request 64722, and scipher888, pull request 176873), unchanged except for the
namespace and the name of its last theorem. Parts 6 and 7 are new: for each run a window of
consecutive terms is located without computing its index. If x is in S and c is the number of
elements of S below x, then a(c+1) = x (Nat.nth_count); if y is the next element of S after x
(checked by evaluating Nat.minFac with norm_num on the few numbers in between), then the next
term is y (Nat.nth_count_eq_sInf). The differences in the window are then read off.
-/

namespace OMA.P_oeis_a243937_c2.Old

open OMA.S_oeis_a243937_c2

theorem K (m : ℕ) : m ≠ 1 → 2 ≤ m.minFac ∧ (m % 2 = 0 → m.minFac ≤ 2) ∧ (m % 3 = 0 → m.minFac ≤ 3) ∧
    (m % 5 = 0 → m.minFac ≤ 5) ∧ (m.minFac = 2 → m % 2 = 0) ∧ (m.minFac = 3 → m % 3 = 0) ∧
    m.minFac ≠ 4 ∧ (m.minFac = 5 → m % 5 = 0) ∧ m.minFac ≠ 6 := by
  intro h
  have hp := Nat.minFac_prime h
  have hd := Nat.minFac_dvd m
  refine ⟨hp.two_le,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro e <;>
    first | exact Nat.minFac_le_of_dvd (by norm_num) (Nat.dvd_of_mod_eq_zero e) | rw [e] at hp hd <;>
      first | omega | exact absurd hp (by decide)
theorem M (z : ℕ) : (z ∈ S → 6 ≤ z ∧ z % 2 = 0 ∧ z % 6 ≠ 4 ∧ z % 30 ≠ 26) ∧
    (6 ≤ z → z % 6 = 0 ∨ z % 30 = 8 → z ∈ S) := by
  simp only [S,Set.mem_setOf_eq,Nat.even_iff]
  have := K (z - 1)
  have := K (z - 3)
  omega
theorem inf : (Set.ofPred (· ∈ S)).Infinite :=
  Set.infinite_of_not_bddAbove fun ⟨B,hB⟩ => by
    have := hB ((M (6 * B + 6)).2 (by omega) (by omega))
    omega
theorem step (n : ℕ) (hn : 1 ≤ n) : 6 ≤ a n ∧ a n % 2 = 0 ∧ a n % 6 ≠ 4 ∧ a n % 30 ≠ 26 ∧
    a (n + 1) = a n + d n ∧ 0 < d n ∧ d n ≤ 6 - a n % 6 ∧ (a n % 30 = 6 → d n ≤ 2) := by
  obtain ⟨i,rfl⟩ : ∃ i,n = i + 1 := ⟨n - 1,by omega⟩
  simp only [d,a,Nat.add_sub_cancel]
  have hl : ∀ z ∈ S,Nat.nth (· ∈ S) i < z → Nat.nth (· ∈ S) (i + 1) ≤ z := fun z hz h =>
    not_lt.1 fun h' => absurd (Nat.le_nth_of_lt_nth_succ h' hz) (not_le.2 h)
  have := (M _).1 (Nat.nth_mem_of_infinite inf i)
  have := (M _).1 (Nat.nth_mem_of_infinite inf (i + 1))
  have := Nat.nth_strictMono inf i.lt_add_one
  have := hl (Nat.nth (· ∈ S) i + 6 - Nat.nth (· ∈ S) i % 6) ((M _).2 (by omega) (by omega)) (by omega)
  have := fun h => hl (Nat.nth (· ∈ S) i + 2) ((M _).2 (by omega) h) (by omega)
  omega
noncomputable def r (n k : ℕ) := (a n + k) % 30
theorem Q (n : ℕ) (hn : 1 ≤ n) : (d n = 6 → r (n + 1) 18 = r n 18 + 6 ∧ r n 18 < 24) ∧
    (d n = 2 → d (n + 1) = 4 → r (n + 2) 0 = r n 0 + 6 ∧ r n 0 < 24) := by
  have := step n hn;have := step (n + 1) (by omega);have := step (n + 2) (by omega)
  unfold r;simp only [add_assoc,Nat.reduceAdd] at *;omega
theorem old_parts : (∀ n : ℕ, 1 ≤ n → d n = 2 ∨ d n = 4 ∨ d n = 6) ∧
    (∀ n : ℕ, 1 ≤ n → ¬ (d n = 2 ∧ d (n + 1) = 2)) ∧
    (∀ n : ℕ, 1 ≤ n → ¬ (d n = 4 ∧ d (n + 1) = 4)) ∧
    (∀ n : ℕ, 1 ≤ n → ¬ (∀ i : ℕ, i < 5 → d (n + i) = 6)) ∧
    (∀ n : ℕ, 1 ≤ n → ¬ (∀ i : ℕ, i < 5 → d (n + 2 * i) = 2 ∧ d (n + 2 * i + 1) = 4)) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro n hn <;> try intro h
  all_goals have s := fun k => step (n + k) (by omega)
  all_goals have q := fun k => Q (n + k) (by omega)
  · have := s 0;have := s 1;simp only [add_zero] at *;omega
  · have := s 0;have := s 1;have := s 2;simp only [add_assoc,Nat.reduceAdd,add_zero] at *;omega
  · have := s 0;have := s 1;have := s 2;simp only [add_assoc,Nat.reduceAdd,add_zero] at *;omega
  · have := (q 0).1 (h 0 (by omega));have := (q 1).1 (h 1 (by omega));have := (q 2).1 (h 2 (by omega))
    have := (q 3).1 (h 3 (by omega));have := (q 4).1 (h 4 (by omega))
    simp only [add_assoc,Nat.reduceAdd,add_zero] at *
    omega
  · have := (q 0).2 (h 0 (by omega)).1 (h 0 (by omega)).2;have := (q 2).2 (h 1 (by omega)).1 (h 1 (by omega)).2
    have := (q 4).2 (h 2 (by omega)).1 (h 2 (by omega)).2;have := (q 6).2 (h 3 (by omega)).1 (h 3 (by omega)).2
    have := (q 8).2 (h 4 (by omega)).1 (h 4 (by omega)).2
    simp only [add_assoc,Nat.reduceAdd,add_zero] at *
    omega

end OMA.P_oeis_a243937_c2.Old

namespace OMA.P_oeis_a243937_c2

open OMA.S_oeis_a243937_c2
open scoped Classical

theorem infS : (setOf (· ∈ S)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have h6 : 6 * B + 6 ∈ S := by
    refine ⟨by omega, ⟨3 * B + 3, by ring⟩, ?_⟩
    have h1 : (6 * B + 6 - 3).minFac ≤ 3 :=
      Nat.minFac_le_of_dvd (by norm_num) ⟨2 * B + 1, by omega⟩
    have h2 : 6 * B + 6 - 1 ≠ 1 := by omega
    have hp := Nat.minFac_prime h2
    have h3 : (6 * B + 6 - 1).minFac ≠ 2 := by
      intro h
      have := Nat.minFac_dvd (6 * B + 6 - 1)
      rw [h] at this
      omega
    have h4 : (6 * B + 6 - 1).minFac ≠ 3 := by
      intro h
      have := Nat.minFac_dvd (6 * B + 6 - 1)
      rw [h] at this
      omega
    have := hp.two_le
    omega
  have := hB h6
  omega

theorem step1 (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y)
    (hgap : ∀ z, x < z → z < y → z ∉ S) (k : ℕ) (hk : 1 ≤ k) (hak : a k = x) :
    a (k + 1) = y := by
  have hc : Nat.count (· ∈ S) x = k - 1 := by
    apply Nat.nth_injective infS
    rw [Nat.nth_count hx]
    exact hak.symm
  have hc1 : Nat.count (· ∈ S) (x + 1) = k := by
    rw [Nat.count_succ, if_pos hx, hc]
    omega
  have h := Nat.nth_count_eq_sInf (p := (· ∈ S)) (x + 1)
  rw [hc1] at h
  simp only [a, Nat.add_sub_cancel, h]
  apply le_antisymm
  · exact Nat.sInf_le ⟨hy, hxy⟩
  · apply le_csInf (⟨y, hy, hxy⟩ : ({i | i ∈ S ∧ x + 1 ≤ i} : Set ℕ).Nonempty)
    rintro b ⟨hb, hbx⟩
    by_contra hlt
    exact hgap b (by omega) (by omega) hb

theorem first (x : ℕ) (hx : x ∈ S) : a (Nat.count (· ∈ S) x + 1) = x := by
  simp only [a, Nat.add_sub_cancel]
  exact Nat.nth_count hx

theorem r6_1 : ∃ n, 2 ≤ n ∧ d (n - 1) ≠ 6 ∧ (∀ i, i < 1 → d (n + i) = 6) ∧ d (n + 1) ≠ 6 := by
  have h0 := first 20 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num))
  set c := Nat.count (· ∈ S) 20
  have h1 := step1 20 24 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h0
  simp only [add_assoc, Nat.reduceAdd] at h1
  have h2 := step1 24 30 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h1
  simp only [add_assoc, Nat.reduceAdd] at h2
  have h3 := step1 30 32 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h2
  simp only [add_assoc, Nat.reduceAdd] at h3
  refine ⟨c + 2, by omega, ?_, ?_, ?_⟩
  · simp only [d, show c + 2 - 1 = c + 1 by omega, add_assoc, Nat.reduceAdd, h0, h1, h2, h3]; norm_num
  · intro i hi
    interval_cases i <;> simp only [d, add_zero, add_assoc, Nat.reduceAdd, h0, h1, h2, h3] <;> norm_num
  · simp only [d, add_zero, add_assoc, Nat.reduceAdd, h0, h1, h2, h3]; norm_num

theorem r6_2 : ∃ n, 2 ≤ n ∧ d (n - 1) ≠ 6 ∧ (∀ i, i < 2 → d (n + i) = 6) ∧ d (n + 2) ≠ 6 := by
  have h0 := first 44 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num))
  set c := Nat.count (· ∈ S) 44
  have h1 := step1 44 48 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h0
  simp only [add_assoc, Nat.reduceAdd] at h1
  have h2 := step1 48 54 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h1
  simp only [add_assoc, Nat.reduceAdd] at h2
  have h3 := step1 54 60 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h2
  simp only [add_assoc, Nat.reduceAdd] at h3
  have h4 := step1 60 62 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h3
  simp only [add_assoc, Nat.reduceAdd] at h4
  refine ⟨c + 2, by omega, ?_, ?_, ?_⟩
  · simp only [d, show c + 2 - 1 = c + 1 by omega, add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4]; norm_num
  · intro i hi
    interval_cases i <;> simp only [d, add_zero, add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4] <;> norm_num
  · simp only [d, add_zero, add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4]; norm_num

theorem r6_3 : ∃ n, 2 ≤ n ∧ d (n - 1) ≠ 6 ∧ (∀ i, i < 3 → d (n + i) = 6) ∧ d (n + 3) ≠ 6 := by
  have h0 := first 248 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num))
  set c := Nat.count (· ∈ S) 248
  have h1 := step1 248 252 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h0
  simp only [add_assoc, Nat.reduceAdd] at h1
  have h2 := step1 252 258 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h1
  simp only [add_assoc, Nat.reduceAdd] at h2
  have h3 := step1 258 264 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h2
  simp only [add_assoc, Nat.reduceAdd] at h3
  have h4 := step1 264 270 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h3
  simp only [add_assoc, Nat.reduceAdd] at h4
  have h5 := step1 270 272 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h4
  simp only [add_assoc, Nat.reduceAdd] at h5
  refine ⟨c + 2, by omega, ?_, ?_, ?_⟩
  · simp only [d, show c + 2 - 1 = c + 1 by omega, add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5]; norm_num
  · intro i hi
    interval_cases i <;> simp only [d, add_zero, add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5] <;> norm_num
  · simp only [d, add_zero, add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5]; norm_num

theorem r6_4 : ∃ n, 2 ≤ n ∧ d (n - 1) ≠ 6 ∧ (∀ i, i < 4 → d (n + i) = 6) ∧ d (n + 4) ≠ 6 := by
  have h0 := first 1898 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num))
  set c := Nat.count (· ∈ S) 1898
  have h1 := step1 1898 1902 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h0
  simp only [add_assoc, Nat.reduceAdd] at h1
  have h2 := step1 1902 1908 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h1
  simp only [add_assoc, Nat.reduceAdd] at h2
  have h3 := step1 1908 1914 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h2
  simp only [add_assoc, Nat.reduceAdd] at h3
  have h4 := step1 1914 1920 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h3
  simp only [add_assoc, Nat.reduceAdd] at h4
  have h5 := step1 1920 1926 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h4
  simp only [add_assoc, Nat.reduceAdd] at h5
  have h6 := step1 1926 1928 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h5
  simp only [add_assoc, Nat.reduceAdd] at h6
  refine ⟨c + 2, by omega, ?_, ?_, ?_⟩
  · simp only [d, show c + 2 - 1 = c + 1 by omega, add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6]; norm_num
  · intro i hi
    interval_cases i <;> simp only [d, add_zero, add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6] <;> norm_num
  · simp only [d, add_zero, add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6]; norm_num

theorem r24_1 : ∃ n, 3 ≤ n ∧ ¬ (d (n - 2) = 2 ∧ d (n - 1) = 4) ∧ (∀ i, i < 1 → d (n + 2 * i) = 2 ∧ d (n + 2 * i + 1) = 4) ∧ ¬ (d (n + 2 * 1) = 2 ∧ d (n + 2 * 1 + 1) = 4) := by
  have h0 := first 128 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num))
  set c := Nat.count (· ∈ S) 128
  have h1 := step1 128 132 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h0
  simp only [add_assoc, Nat.reduceAdd] at h1
  have h2 := step1 132 138 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h1
  simp only [add_assoc, Nat.reduceAdd] at h2
  have h3 := step1 138 140 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h2
  simp only [add_assoc, Nat.reduceAdd] at h3
  have h4 := step1 140 144 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h3
  simp only [add_assoc, Nat.reduceAdd] at h4
  have h5 := step1 144 150 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h4
  simp only [add_assoc, Nat.reduceAdd] at h5
  refine ⟨c + 3, by omega, ?_, ?_, ?_⟩
  · simp only [d, show c + 3 - 2 = c + 1 by omega, show c + 3 - 1 = c + 2 by omega, add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5]; norm_num
  · intro i hi
    interval_cases i <;> simp only [d, add_zero, mul_zero, add_assoc, Nat.reduceAdd, Nat.reduceMul, h0, h1, h2, h3, h4, h5] <;> norm_num
  · simp only [d, add_zero, mul_zero, add_assoc, Nat.reduceAdd, Nat.reduceMul, h0, h1, h2, h3, h4, h5]; norm_num

theorem r24_2 : ∃ n, 3 ≤ n ∧ ¬ (d (n - 2) = 2 ∧ d (n - 1) = 4) ∧ (∀ i, i < 2 → d (n + 2 * i) = 2 ∧ d (n + 2 * i + 1) = 4) ∧ ¬ (d (n + 2 * 2) = 2 ∧ d (n + 2 * 2 + 1) = 4) := by
  have h0 := first 110 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num))
  set c := Nat.count (· ∈ S) 110
  have h1 := step1 110 114 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h0
  simp only [add_assoc, Nat.reduceAdd] at h1
  have h2 := step1 114 120 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h1
  simp only [add_assoc, Nat.reduceAdd] at h2
  have h3 := step1 120 122 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h2
  simp only [add_assoc, Nat.reduceAdd] at h3
  have h4 := step1 122 126 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h3
  simp only [add_assoc, Nat.reduceAdd] at h4
  have h5 := step1 126 128 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h4
  simp only [add_assoc, Nat.reduceAdd] at h5
  have h6 := step1 128 132 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h5
  simp only [add_assoc, Nat.reduceAdd] at h6
  have h7 := step1 132 138 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h6
  simp only [add_assoc, Nat.reduceAdd] at h7
  refine ⟨c + 3, by omega, ?_, ?_, ?_⟩
  · simp only [d, show c + 3 - 2 = c + 1 by omega, show c + 3 - 1 = c + 2 by omega, add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7]; norm_num
  · intro i hi
    interval_cases i <;> simp only [d, add_zero, mul_zero, add_assoc, Nat.reduceAdd, Nat.reduceMul, h0, h1, h2, h3, h4, h5, h6, h7] <;> norm_num
  · simp only [d, add_zero, mul_zero, add_assoc, Nat.reduceAdd, Nat.reduceMul, h0, h1, h2, h3, h4, h5, h6, h7]; norm_num

theorem r24_3 : ∃ n, 3 ≤ n ∧ ¬ (d (n - 2) = 2 ∧ d (n - 1) = 4) ∧ (∀ i, i < 3 → d (n + 2 * i) = 2 ∧ d (n + 2 * i + 1) = 4) ∧ ¬ (d (n + 2 * 3) = 2 ∧ d (n + 2 * 3 + 1) = 4) := by
  have h0 := first 20 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num))
  set c := Nat.count (· ∈ S) 20
  have h1 := step1 20 24 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h0
  simp only [add_assoc, Nat.reduceAdd] at h1
  have h2 := step1 24 30 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h1
  simp only [add_assoc, Nat.reduceAdd] at h2
  have h3 := step1 30 32 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h2
  simp only [add_assoc, Nat.reduceAdd] at h3
  have h4 := step1 32 36 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h3
  simp only [add_assoc, Nat.reduceAdd] at h4
  have h5 := step1 36 38 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h4
  simp only [add_assoc, Nat.reduceAdd] at h5
  have h6 := step1 38 42 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h5
  simp only [add_assoc, Nat.reduceAdd] at h6
  have h7 := step1 42 44 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h6
  simp only [add_assoc, Nat.reduceAdd] at h7
  have h8 := step1 44 48 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h7
  simp only [add_assoc, Nat.reduceAdd] at h8
  have h9 := step1 48 54 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h8
  simp only [add_assoc, Nat.reduceAdd] at h9
  refine ⟨c + 3, by omega, ?_, ?_, ?_⟩
  · simp only [d, show c + 3 - 2 = c + 1 by omega, show c + 3 - 1 = c + 2 by omega, add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; norm_num
  · intro i hi
    interval_cases i <;> simp only [d, add_zero, mul_zero, add_assoc, Nat.reduceAdd, Nat.reduceMul, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] <;> norm_num
  · simp only [d, add_zero, mul_zero, add_assoc, Nat.reduceAdd, Nat.reduceMul, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; norm_num

theorem r24_4 : ∃ n, 3 ≤ n ∧ ¬ (d (n - 2) = 2 ∧ d (n - 1) = 4) ∧ (∀ i, i < 4 → d (n + 2 * i) = 2 ∧ d (n + 2 * i + 1) = 4) ∧ ¬ (d (n + 2 * 4) = 2 ∧ d (n + 2 * 4 + 1) = 4) := by
  have h0 := first 48 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num))
  set c := Nat.count (· ∈ S) 48
  have h1 := step1 48 54 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h0
  simp only [add_assoc, Nat.reduceAdd] at h1
  have h2 := step1 54 60 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h1
  simp only [add_assoc, Nat.reduceAdd] at h2
  have h3 := step1 60 62 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h2
  simp only [add_assoc, Nat.reduceAdd] at h3
  have h4 := step1 62 66 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h3
  simp only [add_assoc, Nat.reduceAdd] at h4
  have h5 := step1 66 68 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h4
  simp only [add_assoc, Nat.reduceAdd] at h5
  have h6 := step1 68 72 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h5
  simp only [add_assoc, Nat.reduceAdd] at h6
  have h7 := step1 72 74 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h6
  simp only [add_assoc, Nat.reduceAdd] at h7
  have h8 := step1 74 78 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h7
  simp only [add_assoc, Nat.reduceAdd] at h8
  have h9 := step1 78 80 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h8
  simp only [add_assoc, Nat.reduceAdd] at h9
  have h10 := step1 80 84 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h9
  simp only [add_assoc, Nat.reduceAdd] at h10
  have h11 := step1 84 90 (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) (by norm_num)
    (by intro z h1 h2; interval_cases z <;> (simp only [S, Set.mem_ofPred_eq, Nat.even_iff]; norm_num)) _ (by omega) h10
  simp only [add_assoc, Nat.reduceAdd] at h11
  refine ⟨c + 3, by omega, ?_, ?_, ?_⟩
  · simp only [d, show c + 3 - 2 = c + 1 by omega, show c + 3 - 1 = c + 2 by omega, add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]; norm_num
  · intro i hi
    interval_cases i <;> simp only [d, add_zero, mul_zero, add_assoc, Nat.reduceAdd, Nat.reduceMul, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> norm_num
  · simp only [d, add_zero, mul_zero, add_assoc, Nat.reduceAdd, Nat.reduceMul, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]; norm_num

theorem new6 : ∀ L : ℕ, 1 ≤ L → L ≤ 4 → ∃ n : ℕ, 2 ≤ n ∧ d (n - 1) ≠ 6 ∧
      (∀ i : ℕ, i < L → d (n + i) = 6) ∧ d (n + L) ≠ 6 := by
  intro L h1 h2
  interval_cases L
  · exact r6_1
  · exact r6_2
  · exact r6_3
  · exact r6_4

theorem new24 : ∀ L : ℕ, 1 ≤ L → L ≤ 4 → ∃ n : ℕ, 3 ≤ n ∧ ¬ (d (n - 2) = 2 ∧ d (n - 1) = 4) ∧
      (∀ i : ℕ, i < L → d (n + 2 * i) = 2 ∧ d (n + 2 * i + 1) = 4) ∧
      ¬ (d (n + 2 * L) = 2 ∧ d (n + 2 * L + 1) = 4) := by
  intro L h1 h2
  interval_cases L
  · exact r24_1
  · exact r24_2
  · exact r24_3
  · exact r24_4

end OMA.P_oeis_a243937_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a243937_c2.main := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := OMA.P_oeis_a243937_c2.Old.old_parts
  exact ⟨h1, h2, h3, h4, h5, OMA.P_oeis_a243937_c2.new6, OMA.P_oeis_a243937_c2.new24⟩
