import OMAStatements.S_oeis_a072134_c2
import Mathlib

namespace OMA.P072134c2

open OMA.S_oeis_a072134_c2 PowerSeries

/-! ### The description of the formula section and Barker's lines for it
(taken from the earlier edition and its proof) -/

def v : ℕ → ℤ
  | 0 => 5
  | k+1 => 3*v k+2

def pa (n : ℕ) : ℤ :=
  if n=0 then 3 else if n=1 then 5 else if n=2 then 6 else
    v (n/2-1) + if n%2=0 then 0 else 2

lemma F (n : ℕ) (hn : 3 ≤ n) : pa n = 2 * (3 : ℤ) ^ (n / 2) - if n % 2 = 0 then 1 else -1 := by
  have hv : ∀ k, v k = 6 * (3 : ℤ) ^ k - 1 := fun k => by induction k <;> simp [v, pow_succ, *] <;> ring
  have := pow_succ (3 : ℤ) (n / 2 - 1)
  rw [show n / 2 - 1 + 1 = n / 2 by omega] at this
  simp (disch := omega) only [pa, if_neg, hv]; split_ifs <;> linarith

lemma R (n : ℕ) (hn : 5 < n) : pa n = -pa (n - 1) + 3 * pa (n - 2) + 3 * pa (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  simp (disch := omega) only [F, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show (m + 6) / 2 = m / 2 + 3 by omega, show (m + 5) / 2 = (m + 1) / 2 + 2 by omega,
    show (m + 4) / 2 = m / 2 + 2 by omega, show (m + 3) / 2 = (m + 1) / 2 + 1 by omega]
  grind

theorem barker :
    ((1+X)*(1-3*X^2)*mk pa =
      (3+8*X+2*X^2-11*X^3-9*X^4-3*X^5 : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 2<n →
      (pa n : ℝ) = -(-1:ℝ)^n + (3:ℝ)^(((n:ℝ)-1)/2) *
        (1-(-1:ℝ)^n+Real.sqrt 3+(-1:ℝ)^n*Real.sqrt 3)) ∧
    (∀ n : ℕ, 5<n → pa n = -pa (n-1)+3*pa (n-2)+3*pa (n-3)) := by
  refine ⟨?_, fun n hn => ?_, R⟩
  · rw [show (1 + X) * (1 - 3 * X ^ 2) * mk pa = mk pa * (1 + X ^ 1 - X ^ 2 * 3 - X ^ 3 * 3) by ring,
      show (3 + 8 * X + 2 * X ^ 2 - 11 * X ^ 3 - 9 * X ^ 4 - 3 * X ^ 5 : ℤ⟦X⟧) =
        3 + X * 8 + X ^ 2 * 2 - X ^ 3 * 11 - X ^ 4 * 9 - X ^ 5 * 3 by ring]
    simp only [← map_ofNat (C (R := ℤ))]
    ext (_ | _ | _ | _ | _ | _ | m) <;>
      simp only [mul_sub, mul_add, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X, coeff_C, coeff_mk]
    all_goals try (norm_num [pa, v]; done)
    rw [show m + 1 + 1 + 1 + 1 + 1 + 1 = m + 6 from rfl]; have := R (m + 6) (by omega); simp at *; linarith
  · rw [F n (by omega)]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show 2 * k / 2 = k by omega, if_pos (by omega), show ((2 * k : ℕ) - 1 : ℝ) / 2 = k - 1 / 2 by push_cast; ring,
        Real.rpow_sub (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      field_simp; simp [pow_mul]; ring
    · rw [show (2 * k + 1) / 2 = k by omega, if_neg (by omega), show ((2 * k + 1 : ℕ) - 1 : ℝ) / 2 = k by push_cast; ring,
        Real.rpow_natCast]
      simp [pow_succ, pow_mul]; ring

/-! ### The greedy rule -/

/-- The closed form as natural numbers. -/
def b (n : ℕ) : ℕ :=
  if n = 0 then 3 else if n = 1 then 5 else if n = 2 then 6 else
    if n % 2 = 0 then 2 * 3 ^ (n / 2) - 1 else 2 * 3 ^ (n / 2) + 1

theorem b_cast (n : ℕ) : (b n : ℤ) = pa n := by
  by_cases h : 3 ≤ n
  · rw [F n h]
    have h1 : 1 ≤ 3 ^ (n / 2) := Nat.one_le_pow _ _ (by norm_num)
    simp only [b, if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 1 by omega),
      if_neg (show ¬ n = 2 by omega)]
    split_ifs
    · rw [Nat.cast_sub (by omega)]; push_cast; ring
    · push_cast; ring
  · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [b, pa]

theorem isSum_zero (a : ℕ → ℕ) (m : ℕ) : IsSum a 0 m ↔ m = 0 := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have : s = ∅ := by simpa using hs
    simp [this]
  · rintro rfl; exact ⟨∅, by simp, by simp⟩

theorem isSum_succ (a : ℕ → ℕ) (n m : ℕ) :
    IsSum a (n + 1) m ↔ IsSum a n m ∨ (a n ≤ m ∧ IsSum a n (m - a n)) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    by_cases hn : n ∈ s
    · right
      have h1 : a n + ∑ i ∈ s.erase n, a i = ∑ i ∈ s, a i := Finset.add_sum_erase s a hn
      refine ⟨by omega, s.erase n, ?_, by omega⟩
      intro i hi
      have h2 := Finset.mem_erase.mp hi
      have h3 := Finset.mem_range.mp (hs h2.2)
      exact Finset.mem_range.mpr (by omega)
    · left
      refine ⟨s, ?_, rfl⟩
      intro i hi
      have h3 := Finset.mem_range.mp (hs hi)
      have : i ≠ n := fun h => hn (h ▸ hi)
      exact Finset.mem_range.mpr (by omega)
  · rintro (⟨s, hs, rfl⟩ | ⟨hle, s, hs, hsum⟩)
    · exact ⟨s, fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp (hs hi); omega), rfl⟩
    · have hn : n ∉ s := fun h => by have := Finset.mem_range.mp (hs h); omega
      refine ⟨insert n s, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Finset.mem_range.mpr (by omega)
        · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hs hi); omega)
      · rw [Finset.sum_insert hn, hsum]; omega

theorem isSum_congr (a c : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, a i = c i) (m : ℕ) :
    IsSum a n m ↔ IsSum c n m := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, Finset.sum_congr rfl (fun i hi => (h i (Finset.mem_range.mp (hs hi))).symm)⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp (hs hi)))⟩

theorem b_even (k : ℕ) : b (2 * k + 4) = 2 * 3 ^ (k + 2) - 1 := by
  simp only [b, if_neg (show ¬ 2 * k + 4 = 0 by omega), if_neg (show ¬ 2 * k + 4 = 1 by omega),
    if_neg (show ¬ 2 * k + 4 = 2 by omega), if_pos (show (2 * k + 4) % 2 = 0 by omega),
    show (2 * k + 4) / 2 = k + 2 by omega]

theorem b_odd (k : ℕ) : b (2 * k + 3) = 2 * 3 ^ (k + 1) + 1 := by
  simp only [b, if_neg (show ¬ 2 * k + 3 = 0 by omega), if_neg (show ¬ 2 * k + 3 = 1 by omega),
    if_neg (show ¬ 2 * k + 3 = 2 by omega), if_neg (show ¬ (2 * k + 3) % 2 = 0 by omega),
    show (2 * k + 3) / 2 = k + 1 by omega]

/-- The sums of the first `2k+4` terms. -/
theorem sums_even (k : ℕ) (m : ℕ) :
    IsSum b (2 * k + 4) m ↔
      (m ≤ 2 * 3 ^ (k + 2) + 3 ∧ m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4 ∧ m ≠ 2 * 3 ^ (k + 2) - 1 ∧
        m ≠ 2 * 3 ^ (k + 2) + 1 ∧ m ≠ 2 * 3 ^ (k + 2) + 2) := by
  induction k generalizing m with
  | zero =>
    have b0 : b 0 = 3 := by simp [b]
    have b1 : b 1 = 5 := by simp [b]
    have b2 : b 2 = 6 := by simp [b]
    have b3 : b 3 = 7 := by simp [b]
    simp only [Nat.mul_zero, Nat.zero_add, isSum_succ, isSum_zero, b0, b1, b2, b3]
    norm_num
    omega
  | succ k ih =>
    have e1 : 2 * (k + 1) + 4 = (2 * k + 4 + 1) + 1 := by omega
    have e2 : 2 * k + 4 + 1 = 2 * (k + 1) + 3 := by omega
    have ht : 9 ≤ 3 ^ (k + 2) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp : 3 ^ (k + 1 + 2) = 3 * 3 ^ (k + 2) := by rw [pow_succ]; ring
    have hb1 : b (2 * k + 4 + 1) = 2 * 3 ^ (k + 2) + 1 := by
      rw [e2, b_odd]
    have hb2 := b_even k
    rw [e1, isSum_succ b (2 * k + 4 + 1)]
    simp only [isSum_succ b (2 * k + 4), ih, hb1, hb2, hp]
    generalize 3 ^ (k + 2) = t at *
    omega

theorem not_pow_two (m : ℕ) (hodd : m % 2 = 1) (h1 : 1 < m) : ¬ ∃ k : ℕ, m = 2 ^ k := by
  rintro ⟨k, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at h1
  · have : 2 ^ k % 2 = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ]; omega
    omega

theorem b_secondGen : IsSecondGeneration b := by
  refine ⟨by simp [b], ?_⟩
  intro n
  have b0 : b 0 = 3 := by simp [b]
  have b1 : b 1 = 5 := by simp [b]
  have b2 : b 2 = 6 := by simp [b]
  have b3 : b 3 = 7 := by simp [b]
  have pw : ∀ m : ℕ, (∃ k : ℕ, m = 2 ^ k) → m < 8 → (m = 1 ∨ m = 2 ∨ m = 4) := by
    rintro m ⟨k, rfl⟩ h
    have : k < 3 := by
      by_contra hk
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k <;> simp
  have p4 : ∃ k : ℕ, 4 = 2 ^ k := ⟨2, by norm_num⟩
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | rfl | hn
  · simp only [Nat.reduceAdd, b0, b1]
    refine ⟨by omega, ⟨fun h => ?_, ?_⟩, ?_⟩
    · have := pw _ h (by omega); omega
    · simp only [Nat.zero_add, isSum_succ, isSum_zero, b0, b1]; omega
    · intro m h1 h2
      have : m = 4 := by omega
      subst this
      exact fun h => h.1 p4
  · simp only [Nat.reduceAdd, b1, b2]
    refine ⟨by omega, ⟨fun h => ?_, ?_⟩, ?_⟩
    · have := pw _ h (by omega); omega
    · simp only [isSum_succ, isSum_zero, b0, b1, b2]; omega
    · intro m h1 h2; omega
  · simp only [Nat.reduceAdd, b2, b3]
    refine ⟨by omega, ⟨fun h => ?_, ?_⟩, ?_⟩
    · have := pw _ h (by omega); omega
    · simp only [isSum_succ, isSum_zero, b0, b1, b2, b3]; omega
    · intro m h1 h2; omega
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 3 ∨ n = 2 * k + 4 := by
      rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · exact ⟨j - 2, Or.inr (by omega)⟩
      · exact ⟨j - 1, Or.inl (by omega)⟩
    · -- next term is `2 * 3 ^ (k+2) - 1`
      have ht : 3 ≤ 3 ^ (k + 1) := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ]; ring
      rw [show 2 * k + 3 + 1 = 2 * k + 4 by omega, b_odd, b_even]
      refine ⟨by omega, ⟨not_pow_two _ (by omega) (by omega), ?_⟩, ?_⟩
      · rw [sums_even]; omega
      · intro m h1 h2 hK
        apply hK.2
        rw [sums_even]; omega
    · -- next term is `2 * 3 ^ (k+2) + 1`
      have ht : 9 ≤ 3 ^ (k + 2) := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show 2 * k + 4 + 1 = 2 * (k + 1) + 3 by omega, b_odd, b_even,
        show 2 * (k + 1) + 3 = (2 * k + 4) + 1 by omega, show k + 1 + 1 = k + 2 by omega]
      refine ⟨by omega, ⟨not_pow_two _ (by omega) (by omega), ?_⟩, ?_⟩
      · rw [isSum_succ, b_even, sums_even, sums_even]; omega
      · intro m h1 h2 hK
        apply hK.2
        rw [isSum_succ, b_even, sums_even, sums_even]; omega

theorem secondGen_unique (a c : ℕ → ℕ) (ha : IsSecondGeneration a) (hc : IsSecondGeneration c) :
    a = c := by
  have key : ∀ n, ∀ i ≤ n, a i = c i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have : i = 0 := by omega
      subst this; rw [ha.1, hc.1]
    | succ n ih =>
      intro i hi
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact ih i (by omega)
      · have : i = n + 1 := by omega
        subst this
        have hs : ∀ m, IsSum a (n + 1) m ↔ IsSum c (n + 1) m :=
          isSum_congr a c (n + 1) (fun i hi => ih i (by omega))
        have hk : ∀ m, Kept a (n + 1) m ↔ Kept c (n + 1) m := by
          intro m; unfold Kept; rw [hs]
        obtain ⟨a1, a2, a3⟩ := ha.2 n
        obtain ⟨c1, c2, c3⟩ := hc.2 n
        have hn : a n = c n := ih n le_rfl
        rcases Nat.lt_trichotomy (a (n + 1)) (c (n + 1)) with h | h | h
        · exact absurd ((hk _).mp a2) (c3 _ (by omega) h)
        · exact h
        · exact absurd ((hk _).mpr c2) (a3 _ (by omega) h)
  funext n
  exact key n n le_rfl

end OMA.P072134c2

open OMA.S_oeis_a072134_c2 OMA.P072134c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a072134_c2.main := by
  refine ⟨⟨b, b_secondGen, fun c hc => secondGen_unique c b hc b_secondGen⟩, ?_⟩
  intro a ha
  have hab : a = b := secondGen_unique a b ha b_secondGen
  subst hab
  have hfun : (fun n => (b n : ℤ)) = pa := funext b_cast
  obtain ⟨h1, h2, h3⟩ := barker
  refine ⟨by rw [hfun]; exact h1, ?_, ?_⟩
  · intro n hn
    have := h2 n hn
    rw [← b_cast] at this
    exact_mod_cast this
  · intro n hn
    rw [b_cast, b_cast, b_cast, b_cast]
    exact h3 n hn
