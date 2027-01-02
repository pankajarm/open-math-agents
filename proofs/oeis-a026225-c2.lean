import OMAStatements.S_oeis_a026225_c2
import Mathlib

/-!
Proof of (i): the proof of @Ixionnyu now on upstream main (proofs/oeis-a026225.lean), copied
with the namespace renamed. Proof of (ii), (iii): the count of prime factors p with p % 3 = 2 is
additive over products, and a product of primes other than 3 is 1 mod 3 iff that count is even.
-/

namespace O4a026225

open OMA.S_oeis_a026225_c2

theorem one (N k : ℕ) : stage (N + 1) k = stage N k ∨
    stage (N + 1) k = N + 1 ∧ 1 ≤ N ∧ (k = N + 1 + (N + 1) / 2 ∨ 2 * k = N + 1) := by
  simp only [stage, step, ite_apply, Function.update_apply]
  grind

theorem W (N k : ℕ) : stage N k = 0 ∨ stage N k = 1 ∧ k = 1 ∨ 2 ≤ stage N k ∧ stage N k ≤ N ∧
    (k = stage N k + stage N k / 2 ∨ 2 * k = stage N k) := by
  induction N with
  | zero => simp only [stage]; split <;> omega
  | succ N ih => rcases one N k with h | ⟨h, h1, h2⟩ <;> rw [h] <;> omega

theorem stab (k a b : ℕ) (hab : a ≤ b)
    (h : ∀ N, a ≤ N → N < b → ¬(k = N + 1 + (N + 1) / 2 ∨ 2 * k = N + 1)) :
    stage b k = stage a k := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have := h b hab (by omega)
    rcases one b k with e | e
    · rw [e, ih fun N h1 h2 => h N h1 (by omega)]
    · omega

theorem ev (m k : ℕ) (h : 1 ≤ m) : stage (2 * m) k = if stage (2 * m - 1) m = 0 then
    (if k = m then 2 * m else stage (2 * m - 1) k) else (if k = 3 * m then 2 * m else stage (2 * m - 1) k) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, stage]
  simp only [step, ite_apply, Function.update_apply, Nat.add_sub_cancel]
  grind

theorem od (m : ℕ) (h : 1 ≤ m) : stage (2 * m + 1) (3 * m + 1) = 2 * m + 1 := by
  simp only [stage, step, ite_apply, Function.update_apply]
  grind

theorem t3 (m : ℕ) : InA026225 (3 * m) ↔ InA026225 m := by
  constructor
  · rintro ⟨_ | i, k, h⟩
    · simp at h; omega
    · exact ⟨i, k, by rw [pow_succ] at h; linarith⟩
  · rintro ⟨i, k, h⟩
    exact ⟨i + 1, k, by rw [pow_succ]; linarith⟩

theorem n2 (k : ℕ) (hk : k % 3 = 2) : ¬ InA026225 k := by
  rintro ⟨_ | i, t, rfl⟩ <;> simp [pow_succ, Nat.mul_mod] at hk

theorem ei (k : ℕ) (hk : 1 ≤ k) : stage (2 * k - 1) k ≠ 0 ↔ InA026225 k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  obtain ⟨m, rfl | rfl | rfl⟩ : ∃ m, k = 3 * m ∨ k = 3 * m + 1 ∨ k = 3 * m + 2 := ⟨k / 3, by omega⟩
  · rw [t3, ← ih m (by omega) (by omega),
      stab (3 * m) (2 * m) (2 * (3 * m) - 1) (by omega) (by intros; omega), ev m _ (by omega)]
    have := W (2 * m - 1) (3 * m)
    split_ifs <;> omega
  · refine iff_of_true ?_ ⟨0, m, by simp⟩
    rcases m with _ | m
    · decide
    rw [stab _ (2 * (m + 1) + 1) _ (by omega) (by intros; omega), od _ (by omega)]
    omega
  · exact iff_of_false (by have := W (2 * (3 * m + 2) - 1) (3 * m + 2); omega) (n2 _ (by omega))

theorem partI : ∀ m : ℕ, 1 ≤ m → (IsRecord m ↔ (m = 1 ∨ ¬ InA026225 m)) := by
  intro m hm
  have A (k) (hk : 1 ≤ k) : a k = if stage (2 * k - 1) k = 0 then 2 * k else stage (2 * k - 1) k := by
    rw [a, ev k k hk]; split_ifs <;> omega
  have := W (2 * m - 1) m
  constructor
  · rintro ⟨-, h⟩
    by_contra hc
    push Not at hc
    have e := (ei m hm).2 hc.2
    have := mt (n2 m) (not_not.2 hc.2)
    have h1 := h (m - 1 - m % 3) (by omega) (by omega)
    have := W (2 * (m - 1 - m % 3) - 1) (m - 1 - m % 3)
    rw [A _ (by omega), A m hm] at h1
    split_ifs at h1 <;> omega
  · intro h
    refine ⟨hm, fun j hj hjm => ?_⟩
    rcases h with rfl | h
    · omega
    rw [A j hj, A m hm, if_pos (not_not.1 (mt (ei m hm).1 h))]
    have := W (2 * j - 1) j
    split_ifs <;> omega

theorem listmod (L : List ℕ) (h : ∀ p ∈ L, p % 3 = 1 ∨ p % 3 = 2) :
    L.prod % 3 = if Even (L.filter (fun p => p % 3 = 2)).length then 1 else 2 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp := h p (by simp)
    have ih := ih (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, ih]
    rcases hp with hp | hp
    · simp [hp]
      split_ifs <;> omega
    · simp only [List.filter_cons, hp, decide_true, if_true, List.length_cons,
        Nat.even_add_one]
      split_ifs <;> simp_all

theorem mod_of_coprime (r : ℕ) (hr : r ≠ 0) (h3 : ¬ 3 ∣ r) :
    r % 3 = if Even (numPF32 r) then 1 else 2 := by
  have := listmod (Nat.primeFactorsList r) (fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactorsList hp
    have hpd := Nat.dvd_of_mem_primeFactorsList hp
    have : p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).1 h3p).symm
      exact h3 (this ▸ hpd)
    omega)
  rwa [Nat.prod_primeFactorsList hr] at this

theorem numPF32_mul (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    numPF32 (x * y) = numPF32 x + numPF32 y := by
  unfold numPF32
  rw [((Nat.perm_primeFactorsList_mul hx hy).filter _).length_eq, List.filter_append,
    List.length_append]

theorem numPF32_pow3 (i : ℕ) : numPF32 (3 ^ i) = 0 := by
  unfold numPF32
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactorsList hp
  have hpd := Nat.dvd_of_mem_primeFactorsList hp
  have : p = 3 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).1 (hpr.dvd_of_dvd_pow hpd)
  simp [this]

theorem partII (m : ℕ) (hm : 1 ≤ m) : InA026225 m ↔ Even (numPF32 m) := by
  obtain ⟨v, r, hr3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) 3 (by norm_num)
  have hr0 : r ≠ 0 := by rintro rfl; simp at hm
  rw [numPF32_mul _ _ (by positivity) hr0, numPF32_pow3, zero_add]
  have hmod := mod_of_coprime r hr0 hr3
  constructor
  · rintro ⟨i, k, h⟩
    by_contra hne
    rw [if_neg hne] at hmod
    have h1 : ¬ 3 ∣ (3 * k + 1) := by omega
    have e1 := congrArg (fun t => padicValNat 3 t) h
    rw [padicValNat.mul (by positivity) hr0, padicValNat.mul (by positivity) (by omega),
      padicValNat.prime_pow, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hr3, padicValNat.eq_zero_of_not_dvd h1] at e1
    simp only [add_zero] at e1
    subst e1
    have : r = 3 * k + 1 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    omega
  · intro he
    rw [if_pos he] at hmod
    exact ⟨v, r / 3, by congr 1; omega⟩

theorem partIII (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxs : InA026225 x) (hys : InA026225 y) :
    InA026225 (x * y) ∧ (y ∣ x → InA026225 (x / y)) := by
  rw [partII x hx] at hxs
  rw [partII y hy] at hys
  refine ⟨?_, fun hd => ?_⟩
  · rw [partII _ (Nat.one_le_iff_ne_zero.2 (by positivity)),
      numPF32_mul _ _ (by omega) (by omega)]
    exact hxs.add hys
  · obtain ⟨z, rfl⟩ := hd
    have hz : z ≠ 0 := by rintro rfl; simp at hx
    rw [Nat.mul_div_cancel_left _ (by omega), partII _ (Nat.one_le_iff_ne_zero.2 hz)]
    rw [numPF32_mul _ _ (by omega) hz] at hxs
    exact (Nat.even_add.1 hxs).1 hys

end O4a026225

theorem OMA.solution : type_of% @OMA.S_oeis_a026225_c2.main :=
  ⟨O4a026225.partI, O4a026225.partII, O4a026225.partIII⟩
