import OMAStatements.S_oeis_a333905_c2

/-!
Proof outline. The first eight terms 1, 2, 3, 4, 5, 6, 10, 8 are found one by one: at each
step the stated value is eligible and no smaller value is. From then on the reversed history
after 2k+8 terms begins with 8*2^k, 10*2^k and every other term is at most 10*2^k. The join of
b with y is 10*b*10^d + y. With last terms 10*2^k, 8*2^k the divisibility forces 10*2^k to
divide the new term, and the least unused multiple is 20*2^k; with last terms 8*2^k, 20*2^k it
forces 8*2^k to divide the new term, and the least unused multiple is 16*2^k.
-/

namespace OMA.P_oeis_a333905_c2

open OMA.S_oeis_a333905_c2

theorem least_eq (h : List ℕ) (y : ℕ) (he : eligible h y = true)
    (hm : ∀ z < y, eligible h z = false) : leastNext h = y := by
  apply le_antisymm
  · exact Nat.sInf_le he
  · apply le_csInf ⟨y, he⟩
    intro z hz
    by_contra hlt
    have h1 := hm z (by omega)
    have h2 : eligible h z = true := hz
    rw [h1] at h2
    exact Bool.false_ne_true h2

theorem jd_small (x y : ℕ) (hy : y < 10) : joinDecimal x y = x * 10 + y := by
  simp [joinDecimal, Nat.log_of_lt hy]

theorem jd_ten (x : ℕ) : joinDecimal x 10 = x * 100 + 10 := by
  have h : Nat.log 10 10 = 1 := by
    rw [Nat.log_eq_iff (by norm_num)]
    norm_num
  simp [joinDecimal, h]
  ring

theorem elig_iff (b a : ℕ) (t : List ℕ) (y : ℕ) :
    eligible (b :: a :: t) y = true ↔
      0 < y ∧ y ≠ b ∧ y ≠ a ∧ y ∉ t ∧ a ∣ joinDecimal b y := by
  simp [eligible]
  tauto

theorem hist_succ (n : ℕ) : history (n + 1) = leastNext (history n) :: history n := rfl

theorem h1 : history 1 = [1] := by
  rw [hist_succ, show history 0 = [] from rfl, least_eq [] 1 (by simp [eligible])]
  intro z hz
  interval_cases z
  simp [eligible]

theorem h2 : history 2 = [2, 1] := by
  rw [hist_succ, h1, least_eq [1] 2 (by simp [eligible])]
  intro z hz
  interval_cases z <;> simp [eligible]

theorem h3 : history 3 = [3, 2, 1] := by
  rw [hist_succ, h2, least_eq [2, 1] 3 (by simp [eligible])]
  intro z hz
  interval_cases z <;> simp [eligible]

theorem h4 : history 4 = [4, 3, 2, 1] := by
  rw [hist_succ, h3, least_eq [3, 2, 1] 4 (by simp [eligible, jd_small])]
  intro z hz
  interval_cases z <;> simp [eligible]

theorem h5 : history 5 = [5, 4, 3, 2, 1] := by
  rw [hist_succ, h4, least_eq [4, 3, 2, 1] 5 (by simp [eligible, jd_small])]
  intro z hz
  interval_cases z <;> simp [eligible]

theorem h6 : history 6 = [6, 5, 4, 3, 2, 1] := by
  rw [hist_succ, h5, least_eq [5, 4, 3, 2, 1] 6 (by simp [eligible, jd_small])]
  intro z hz
  interval_cases z <;> simp [eligible]

theorem h7 : history 7 = [10, 6, 5, 4, 3, 2, 1] := by
  rw [hist_succ, h6, least_eq [6, 5, 4, 3, 2, 1] 10 (by simp [eligible, jd_ten])]
  intro z hz
  interval_cases z <;> simp [eligible, jd_small]

theorem h8 : history 8 = [8, 10, 6, 5, 4, 3, 2, 1] := by
  rw [hist_succ, h7, least_eq [10, 6, 5, 4, 3, 2, 1] 8 (by simp [eligible, jd_small])]
  intro z hz
  interval_cases z <;> simp [eligible, jd_small]

/-- With last terms a, b (b the latest) where a divides 10*b, the new term is the least
unused multiple of a. -/
theorem stepA (P : ℕ) (hP : 0 < P) (t : List ℕ) (ht : ∀ z ∈ t, z ≤ 10 * P) :
    leastNext (8 * P :: 10 * P :: t) = 20 * P := by
  apply least_eq
  · rw [elig_iff]
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro hmem
      have := ht _ hmem
      omega
    · exact ⟨8 * 10 ^ Nat.log 10 (20 * P) + 2, by unfold joinDecimal; ring⟩
  · intro z hz
    by_contra hne
    have he : eligible (8 * P :: 10 * P :: t) z = true := by
      cases hc : eligible (8 * P :: 10 * P :: t) z
      · exact absurd hc hne
      · rfl
    rw [elig_iff] at he
    obtain ⟨hz0, _, hz2, _, hd⟩ := he
    have hd1 : 10 * P ∣ 8 * P * 10 ^ Nat.log 10 z * 10 :=
      ⟨8 * 10 ^ Nat.log 10 z, by ring⟩
    have hd2 : 10 * P ∣ z := (Nat.dvd_add_right hd1).mp hd
    obtain ⟨c, hc⟩ := hd2
    have hc1 : c = 1 := by
      rcases Nat.lt_or_ge c 2 with h | h
      · rcases Nat.eq_zero_or_pos c with h0 | h0
        · subst h0; omega
        · omega
      · have : 10 * P * 2 ≤ 10 * P * c := Nat.mul_le_mul_left _ h
        omega
    subst hc1
    omega

theorem stepB (P : ℕ) (hP : 0 < P) (t : List ℕ) (ht : ∀ z ∈ t, z ≤ 10 * P) :
    leastNext (20 * P :: 8 * P :: 10 * P :: t) = 16 * P := by
  apply least_eq
  · rw [elig_iff]
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · omega
      · have := ht _ h
        omega
    · exact ⟨25 * 10 ^ Nat.log 10 (16 * P) + 2, by unfold joinDecimal; ring⟩
  · intro z hz
    by_contra hne
    have he : eligible (20 * P :: 8 * P :: 10 * P :: t) z = true := by
      cases hc : eligible (20 * P :: 8 * P :: 10 * P :: t) z
      · exact absurd hc hne
      · rfl
    rw [elig_iff] at he
    obtain ⟨hz0, _, hz2, _, hd⟩ := he
    have hd1 : 8 * P ∣ 20 * P * 10 ^ Nat.log 10 z * 10 :=
      ⟨25 * 10 ^ Nat.log 10 z, by ring⟩
    have hd2 : 8 * P ∣ z := (Nat.dvd_add_right hd1).mp hd
    obtain ⟨c, hc⟩ := hd2
    have hc1 : c = 1 := by
      rcases Nat.lt_or_ge c 2 with h | h
      · rcases Nat.eq_zero_or_pos c with h0 | h0
        · subst h0; omega
        · omega
      · have : 8 * P * 2 ≤ 8 * P * c := Nat.mul_le_mul_left _ h
        omega
    subst hc1
    omega

theorem inv (k : ℕ) : ∃ t : List ℕ,
    history (2 * k + 8) = 8 * 2 ^ k :: 10 * 2 ^ k :: t ∧ ∀ z ∈ t, z ≤ 10 * 2 ^ k := by
  induction k with
  | zero =>
    refine ⟨[6, 5, 4, 3, 2, 1], by rw [h8]; rfl, ?_⟩
    intro z hz
    simp at hz
    omega
  | succ k ih =>
    obtain ⟨t, hh, ht⟩ := ih
    have hP : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
    have e9 : history (2 * k + 9) = 20 * 2 ^ k :: 8 * 2 ^ k :: 10 * 2 ^ k :: t := by
      rw [hist_succ, hh, stepA _ hP t ht]
    have e10 : history (2 * k + 10)
        = 16 * 2 ^ k :: 20 * 2 ^ k :: 8 * 2 ^ k :: 10 * 2 ^ k :: t := by
      rw [hist_succ, e9, stepB _ hP t ht]
    refine ⟨8 * 2 ^ k :: 10 * 2 ^ k :: t, ?_, ?_⟩
    · rw [show 2 * (k + 1) + 8 = 2 * k + 10 by ring, e10, pow_succ]
      congr 1
      · ring
      · congr 1
        ring
    · intro z hz
      rw [pow_succ]
      rcases List.mem_cons.mp hz with h | h
      · omega
      · rcases List.mem_cons.mp h with h | h
        · omega
        · have := ht _ h
          omega

theorem seq_even (k : ℕ) : sequence (2 * k + 8) = 8 * (2 : ℤ) ^ k := by
  obtain ⟨t, hh, _⟩ := inv k
  unfold OMA.S_oeis_a333905_c2.sequence
  rw [hh]
  simp

theorem seq_odd (k : ℕ) : sequence (2 * k + 7) = 10 * (2 : ℤ) ^ k := by
  obtain ⟨t, hh, _⟩ := inv k
  have h := hist_succ (2 * k + 7)
  rw [show 2 * k + 7 + 1 = 2 * k + 8 by ring, hh] at h
  have h' := (List.cons.inj h).2
  unfold OMA.S_oeis_a333905_c2.sequence
  rw [← h']
  simp

theorem rec2 (k : ℕ) : sequence (k + 9) = 2 * sequence (k + 7) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [show 2 * j + 9 = 2 * (j + 1) + 7 by ring, seq_odd, seq_odd, pow_succ]
    ring
  · rw [show 2 * j + 1 + 9 = 2 * (j + 1) + 8 by ring,
      show 2 * j + 1 + 7 = 2 * j + 8 by ring, seq_even, seq_even, pow_succ]
    ring

theorem s0 : sequence 0 = 0 := rfl
theorem s1 : sequence 1 = 1 := by unfold OMA.S_oeis_a333905_c2.sequence; rw [h1]; rfl
theorem s2 : sequence 2 = 2 := by unfold OMA.S_oeis_a333905_c2.sequence; rw [h2]; rfl
theorem s3 : sequence 3 = 3 := by unfold OMA.S_oeis_a333905_c2.sequence; rw [h3]; rfl
theorem s4 : sequence 4 = 4 := by unfold OMA.S_oeis_a333905_c2.sequence; rw [h4]; rfl
theorem s5 : sequence 5 = 5 := by unfold OMA.S_oeis_a333905_c2.sequence; rw [h5]; rfl
theorem s6 : sequence 6 = 6 := by unfold OMA.S_oeis_a333905_c2.sequence; rw [h6]; rfl
theorem s7 : sequence 7 = 10 := by unfold OMA.S_oeis_a333905_c2.sequence; rw [h7]; rfl
theorem s8 : sequence 8 = 8 := by unfold OMA.S_oeis_a333905_c2.sequence; rw [h8]; rfl

theorem gf (n : ℕ) : lag 0 n - 2 * lag 2 n = numerator n := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp [lag, numerator, s0, s1, s2, s3, s4, s5, s6, s7, s8]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    have h1 : lag 0 (k + 9) = sequence (k + 9) := by simp [lag]
    have h2 : lag 2 (k + 9) = sequence (k + 7) := by
      unfold lag
      rw [if_pos (by omega)]
      rfl
    have h3 : numerator (k + 9) = 0 := by
      unfold numerator
      simp
    rw [h1, h2, h3, rec2]
    ring

theorem main' :
    (∀ n : ℕ, lag 0 n - 2*lag 2 n = numerator n) ∧
    (∀ k : ℕ, sequence (k+9) = 2*sequence (k+7)) ∧
    (∀ k : ℕ, sequence (2*k+7) = 10*(2:ℤ)^k ∧
      sequence (2*k+8) = 8*(2:ℤ)^k) :=
  ⟨gf, rec2, fun k => ⟨seq_odd k, seq_even k⟩⟩

end OMA.P_oeis_a333905_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a333905_c2.main := OMA.P_oeis_a333905_c2.main'
