import OMAStatements.S_oeis_a144637_integrality_parity

open PowerSeries

namespace OMA.S_oeis_a144637_integrality_parity_Proof

open OMA.S_oeis_a144637_integrality_parity

private lemma coeff_natCast_mul {R : Type*} [Semiring R] (k n : ℕ) (f : PowerSeries R) :
    coeff n ((k : PowerSeries R) * f) = (k : R) * coeff n f := by
  rw [← map_natCast C k, coeff_C_mul]

private lemma coeff_succ_X_mul' {R : Type*} [Semiring R] (n : ℕ) (f : PowerSeries R) :
    coeff (n + 1) (X * f) = coeff n f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a X * coeff b f)]
  rw [Finset.sum_eq_single 1]
  · simp [coeff_X]
  · intro b _ hb
    simp [coeff_X, hb]
  · intro h
    exfalso
    exact h (Finset.mem_range.mpr (by omega))

private def y : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    (if n = 1 then (1 : ℤ) else 0)
      - 6 * y n
      - 3 * ∑ i : Fin n, y (i.1 + 1) * y (n - i.1)
      - 36 * ∑ i : Fin n, y (i.1 + 1) *
          ∑ j : Fin (n - 1 - i.1), y (j.1 + 1) * y (n - 1 - i.1 - j.1)
termination_by m => m
decreasing_by
  all_goals omega

private lemma y_zero : y 0 = 0 := by simp [y]

private lemma y_one : y 1 = 0 := by
  rw [y]
  simp [y_zero]

private lemma y_two : y 2 = 1 := by
  rw [y]
  simp [y_one]

private def Y : PowerSeries ℤ := PowerSeries.mk y

private lemma coeff_Y (n : ℕ) : coeff n Y = y n := by
  simp [Y]

private lemma coeff_Y_sq_zero : coeff 0 (Y ^ 2) = 0 := by
  rw [sq, coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff, coeff_Y, y_zero]
  simp

private lemma coeff_Y_sq_succ (n : ℕ) :
    coeff (n + 1) (Y ^ 2) = ∑ i : Fin n, y (i.1 + 1) * y (n - i.1) := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a Y * coeff b Y)]
  simp only [coeff_Y]
  rw [Finset.sum_range_succ', y_zero, zero_mul, add_zero]
  have hsub : ∀ k ∈ Finset.range (n + 1), y (k + 1) * y (n + 1 - (k + 1)) = y (k + 1) * y (n - k) := by
    intro k _
    have : n + 1 - (k + 1) = n - k := by omega
    rw [this]
  rw [Finset.sum_congr rfl hsub, Finset.sum_range_succ, Nat.sub_self, y_zero, mul_zero, add_zero]
  exact (Fin.sum_univ_eq_sum_range (fun k => y (k + 1) * y (n - k)) n).symm

private lemma coeff_Y_cube_zero : coeff 0 (Y ^ 3) = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, coeff_zero_eq_constantCoeff, map_mul,
    ← coeff_zero_eq_constantCoeff, coeff_Y, y_zero]
  simp

private lemma coeff_Y_cube_succ (n : ℕ) :
    coeff (n + 1) (Y ^ 3) =
      ∑ i : Fin n, y (i.1 + 1) *
        ∑ j : Fin (n - 1 - i.1), y (j.1 + 1) * y (n - 1 - i.1 - j.1) := by
  rw [show Y ^ 3 = Y * Y ^ 2 by ring, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a Y * coeff b (Y ^ 2))]
  simp only [coeff_Y]
  rw [Finset.sum_range_succ', y_zero, zero_mul, add_zero]
  have hsub : ∀ k ∈ Finset.range (n + 1),
      y (k + 1) * coeff (n + 1 - (k + 1)) (Y ^ 2) = y (k + 1) * coeff (n - k) (Y ^ 2) := by
    intro k _
    have : n + 1 - (k + 1) = n - k := by omega
    rw [this]
  rw [Finset.sum_congr rfl hsub, Finset.sum_range_succ, Nat.sub_self, coeff_Y_sq_zero, mul_zero, add_zero]
  rw [← Fin.sum_univ_eq_sum_range (fun k => y (k + 1) * coeff (n - k) (Y ^ 2)) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnk : n - i.1 = (n - 1 - i.1) + 1 := by omega
  rw [hnk, coeff_Y_sq_succ]

private lemma Y_eq :
    36 * Y ^ 3 + 3 * Y ^ 2 + (1 + 6 * X) * Y = X ^ 2 := by
  ext m
  cases m with
  | zero =>
    have hY0 : constantCoeff Y = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_Y, y_zero]
    simp [coeff_zero_eq_constantCoeff, hY0]
  | succ n =>
    have hmul : (1 + 6 * X) * Y = Y + 6 * (X * Y) := by ring
    rw [hmul, map_add, map_add, map_add,
      show (36 : PowerSeries ℤ) = ((36 : ℕ) : PowerSeries ℤ) from rfl, coeff_natCast_mul,
      show (3 : PowerSeries ℤ) = ((3 : ℕ) : PowerSeries ℤ) from rfl, coeff_natCast_mul,
      show (6 : PowerSeries ℤ) = ((6 : ℕ) : PowerSeries ℤ) from rfl, coeff_natCast_mul,
      coeff_succ_X_mul', coeff_X_pow]
    push_cast
    rw [coeff_Y_cube_succ, coeff_Y_sq_succ, coeff_Y, coeff_Y]
    have hy := y.eq_2 n
    by_cases h1 : n = 1
    · subst h1
      simp only [↓reduceIte] at hy ⊢
      linarith
    · have hne : n + 1 ≠ 2 := by omega
      simp only [h1, hne, ↓reduceIte] at hy ⊢
      linarith

private noncomputable def A0 : PowerSeries ℚ :=
  PowerSeries.mk fun n => 18 * (y n : ℚ) / (6 : ℚ) ^ n

private lemma coeff_A0 (n : ℕ) : coeff n A0 = 18 * (y n : ℚ) / (6 : ℚ) ^ n := by
  simp [A0]

private lemma coeff_A0_sq (n : ℕ) :
    coeff n (A0 ^ 2) = 324 / (6 : ℚ) ^ n * ((coeff n (Y ^ 2) : ℤ) : ℚ) := by
  rw [sq, sq, coeff_mul, coeff_mul]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := by simpa using hp
  rw [coeff_A0, coeff_A0, coeff_Y, coeff_Y]
  have hpow : (6 : ℚ) ^ n = (6 : ℚ) ^ p.1 * (6 : ℚ) ^ p.2 := by
    rw [← pow_add, hsum]
  rw [hpow]
  field_simp
  ring

private lemma coeff_A0_cube (n : ℕ) :
    coeff n (A0 ^ 3) = 5832 / (6 : ℚ) ^ n * ((coeff n (Y ^ 3) : ℤ) : ℚ) := by
  rw [show A0 ^ 3 = A0 * A0 ^ 2 by ring, show Y ^ 3 = Y * Y ^ 2 by ring, coeff_mul, coeff_mul]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := by simpa using hp
  rw [coeff_A0, coeff_A0_sq, coeff_Y]
  have hpow : (6 : ℚ) ^ n = (6 : ℚ) ^ p.1 * (6 : ℚ) ^ p.2 := by
    rw [← pow_add, hsum]
  rw [hpow]
  field_simp
  ring

private lemma isEgf_A0 : IsEgf A0 := by
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff, coeff_A0, y_zero]
    simp
  · ext m
    have hY := congrArg (coeff m) Y_eq
    have hmulA : 18 * (1 + X) * A0 = 18 * A0 + 18 * (X * A0) := by ring
    have hmulY : (1 + 6 * X) * Y = Y + 6 * (X * Y) := by ring
    rw [hmulA]
    rw [hmulY] at hY
    cases m with
    | zero =>
      have hA0 : constantCoeff A0 = 0 := by
        rw [← coeff_zero_eq_constantCoeff, coeff_A0, y_zero]; simp
      simp [coeff_zero_eq_constantCoeff, hA0]
    | succ n =>
      have hLHS :
          coeff (n + 1) (2 * A0 ^ 3 + 3 * A0 ^ 2 + (18 * A0 + 18 * (X * A0))) =
            2 * coeff (n + 1) (A0 ^ 3) + 3 * coeff (n + 1) (A0 ^ 2) +
              (18 * coeff (n + 1) A0 + 18 * coeff n A0) := by
        rw [map_add, map_add, map_add,
          show (2 : PowerSeries ℚ) = ((2 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
          show (3 : PowerSeries ℚ) = ((3 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
          show (18 : PowerSeries ℚ) = ((18 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
          coeff_natCast_mul, coeff_succ_X_mul']
        norm_num
      have hRHS : coeff (n + 1) (9 * (X : PowerSeries ℚ) ^ 2) =
          9 * if n + 1 = 2 then (1 : ℚ) else 0 := by
        rw [show (9 : PowerSeries ℚ) = ((9 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
          coeff_X_pow]
        norm_num
      have hYm :
          36 * coeff (n + 1) (Y ^ 3) + 3 * coeff (n + 1) (Y ^ 2) +
              (coeff (n + 1) Y + 6 * coeff n Y) =
            if n + 1 = 2 then (1 : ℤ) else 0 := by
        rw [map_add, map_add, map_add,
          show (36 : PowerSeries ℤ) = ((36 : ℕ) : PowerSeries ℤ) from rfl, coeff_natCast_mul,
          show (3 : PowerSeries ℤ) = ((3 : ℕ) : PowerSeries ℤ) from rfl, coeff_natCast_mul,
          show (6 : PowerSeries ℤ) = ((6 : ℕ) : PowerSeries ℤ) from rfl, coeff_natCast_mul,
          coeff_succ_X_mul', coeff_X_pow] at hY
        simpa using hY
      have hYq :
          (36 : ℚ) * ((coeff (n + 1) (Y ^ 3) : ℤ) : ℚ) + 3 * ((coeff (n + 1) (Y ^ 2) : ℤ) : ℚ) +
              (((coeff (n + 1) Y : ℤ) : ℚ) + 6 * ((coeff n Y : ℤ) : ℚ)) =
            if n + 1 = 2 then (1 : ℚ) else 0 := by
        have hcast := congrArg (fun z : ℤ => (z : ℚ)) hYm
        by_cases h2 : n + 1 = 2
        · simp only [h2, ↓reduceIte] at hcast ⊢
          push_cast at hcast
          exact hcast
        · simp only [h2, ↓reduceIte] at hcast ⊢
          push_cast at hcast
          exact hcast
      rw [hLHS, hRHS, coeff_A0_cube, coeff_A0_sq, coeff_A0, coeff_A0]
      have hpow : (6 : ℚ) ^ (n + 1) = (6 : ℚ) ^ n * 6 := pow_succ (6 : ℚ) n
      have hLHS' :
          2 * (5832 / (6 : ℚ) ^ (n + 1) * ((coeff (n + 1) (Y ^ 3) : ℤ) : ℚ)) +
              3 * (324 / (6 : ℚ) ^ (n + 1) * ((coeff (n + 1) (Y ^ 2) : ℤ) : ℚ)) +
              (18 * (18 * (y (n + 1) : ℚ) / (6 : ℚ) ^ (n + 1)) +
                18 * (18 * (y n : ℚ) / (6 : ℚ) ^ n)) =
            324 / (6 : ℚ) ^ (n + 1) *
              (36 * ((coeff (n + 1) (Y ^ 3) : ℤ) : ℚ) + 3 * ((coeff (n + 1) (Y ^ 2) : ℤ) : ℚ) +
                (((coeff (n + 1) Y : ℤ) : ℚ) + 6 * ((coeff n Y : ℤ) : ℚ))) := by
        rw [coeff_Y, coeff_Y, hpow]
        field_simp
        ring
      rw [hLHS', hYq]
      split_ifs with h2
      · rw [h2]; norm_num
      · simp

private lemma isEgf_unique {A B : PowerSeries ℚ} (hA : IsEgf A) (hB : IsEgf B) : A = B := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, hA.1, hB.1]
    | succ m =>
      have hA0 : coeff 0 A = 0 := by rw [coeff_zero_eq_constantCoeff]; exact hA.1
      have hB0 : coeff 0 B = 0 := by rw [coeff_zero_eq_constantCoeff]; exact hB.1
      have hsq : coeff (m + 1) (A ^ 2) = coeff (m + 1) (B ^ 2) := by
        rw [sq, sq, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hsum : p.1 + p.2 = m + 1 := by simpa using hp
        by_cases h1 : p.1 = 0
        · rw [h1, hA0, hB0, zero_mul, zero_mul]
        · by_cases h2 : p.2 = 0
          · rw [h2, hA0, hB0, mul_zero, mul_zero]
          · rw [ih p.1 (by omega), ih p.2 (by omega)]
      have hsq_lt : ∀ k < m + 1, coeff k (A ^ 2) = coeff k (B ^ 2) := by
        intro k hk
        rw [sq, sq, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hsum : p.1 + p.2 = k := by simpa using hp
        rw [ih p.1 (by omega), ih p.2 (by omega)]
      have hcube : coeff (m + 1) (A ^ 3) = coeff (m + 1) (B ^ 3) := by
        rw [show A ^ 3 = A * A ^ 2 by ring, show B ^ 3 = B * B ^ 2 by ring, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hsum : p.1 + p.2 = m + 1 := by simpa using hp
        by_cases h1 : p.1 = 0
        · rw [h1, hA0, hB0, zero_mul, zero_mul]
        · by_cases h2 : p.2 = 0
          · have hA20 : coeff 0 (A ^ 2) = 0 := by
              rw [sq, coeff_zero_eq_constantCoeff, map_mul, hA.1, zero_mul]
            have hB20 : coeff 0 (B ^ 2) = 0 := by
              rw [sq, coeff_zero_eq_constantCoeff, map_mul, hB.1, zero_mul]
            rw [h2, hA20, hB20, mul_zero, mul_zero]
          · rw [ih p.1 (by omega), hsq_lt p.2 (by omega)]
      have hEqA := congrArg (coeff (m + 1)) hA.2
      have hEqB := congrArg (coeff (m + 1)) hB.2
      have hmulA : 18 * (1 + X) * A = 18 * A + 18 * (X * A) := by ring
      have hmulB : 18 * (1 + X) * B = 18 * B + 18 * (X * B) := by ring
      rw [hmulA] at hEqA
      rw [hmulB] at hEqB
      have hEqA' :
          2 * coeff (m + 1) (A ^ 3) + 3 * coeff (m + 1) (A ^ 2) +
              (18 * coeff (m + 1) A + 18 * coeff m A) =
            coeff (m + 1) (9 * (X : PowerSeries ℚ) ^ 2) := by
        rw [map_add, map_add, map_add,
          show (2 : PowerSeries ℚ) = ((2 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
          show (3 : PowerSeries ℚ) = ((3 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
          show (18 : PowerSeries ℚ) = ((18 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
          coeff_natCast_mul, coeff_succ_X_mul'] at hEqA
        simpa using hEqA
      have hEqB' :
          2 * coeff (m + 1) (B ^ 3) + 3 * coeff (m + 1) (B ^ 2) +
              (18 * coeff (m + 1) B + 18 * coeff m B) =
            coeff (m + 1) (9 * (X : PowerSeries ℚ) ^ 2) := by
        rw [map_add, map_add, map_add,
          show (2 : PowerSeries ℚ) = ((2 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
          show (3 : PowerSeries ℚ) = ((3 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
          show (18 : PowerSeries ℚ) = ((18 : ℕ) : PowerSeries ℚ) from rfl, coeff_natCast_mul,
          coeff_natCast_mul, coeff_succ_X_mul'] at hEqB
        simpa using hEqB
      have hm : coeff m A = coeff m B := ih m (by omega)
      linarith

private lemma sum_antidiagonal_self_mod_two (f : ℕ → ℤ) (n : ℕ) :
    Even (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * f p.2) ↔
      if n % 2 = 0 then Even (f (n / 2)) else True := by
  let S := Finset.HasAntidiagonal.antidiagonal n
  let Slt := S.filter (fun p => p.1 < p.2)
  let Sgt := S.filter (fun p => p.2 < p.1)
  let Seq := S.filter (fun p => p.1 = p.2)
  have hpart :
      ∑ p ∈ S, f p.1 * f p.2 =
        (∑ p ∈ Slt, f p.1 * f p.2) + (∑ p ∈ Sgt, f p.1 * f p.2) + (∑ p ∈ Seq, f p.1 * f p.2) := by
    have h1 : S = (Slt ∪ Sgt) ∪ Seq := by
      ext p
      simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl (Or.inl ⟨hp, h⟩)
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl (Or.inr ⟨hp, h⟩)
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hd1 : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Slt, Sgt, Finset.mem_filter] at hp1 hp2
      omega
    have hd2 : Disjoint (Slt ∪ Sgt) Seq := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      rcases hp1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    rw [h1, Finset.sum_union hd2, Finset.sum_union hd1]
  have hswap : ∑ p ∈ Slt, f p.1 * f p.2 = ∑ p ∈ Sgt, f p.1 * f p.2 := by
    refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Slt, Sgt, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p hp
      simp only [Slt, Sgt, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p _; simp
    · intro p _; simp
    · intro p _; ring
  rw [hpart, ← hswap]
  have hev_pair : Even ((∑ p ∈ Slt, f p.1 * f p.2) + (∑ p ∈ Slt, f p.1 * f p.2)) :=
    ⟨∑ p ∈ Slt, f p.1 * f p.2, rfl⟩
  rw [Int.even_add, iff_true_intro hev_pair, true_iff]
  split_ifs with hn
  · have hSeq : Seq = {(n / 2, n / 2)} := by
      ext p
      simp only [Seq, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.ext_iff]
      omega
    rw [hSeq, Finset.sum_singleton, Int.even_mul, or_self]
  · have hSeq : Seq = ∅ := by
      ext p
      simp only [Seq, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.notMem_empty, iff_false]
      omega
    rw [hSeq, Finset.sum_empty]
    simp

private lemma odd_y_iff (n : ℕ) (hn : 1 ≤ n) :
    Odd (y n) ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1
      rw [y_one]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨k, hk, h2⟩
        have : 2 ≤ 2 ^ k := by
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        omega
    · by_cases h2 : n = 2
      · subst h2
        rw [y_two]
        exact ⟨fun _ => ⟨1, le_rfl, by norm_num⟩, fun _ => ⟨0, by norm_num⟩⟩
      · have hn3 : 3 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hY := congrArg (coeff (m + 1)) Y_eq
        have hmulY : (1 + 6 * X) * Y = Y + 6 * (X * Y) := by ring
        rw [hmulY] at hY
        have hEq :
            36 * coeff (m + 1) (Y ^ 3) + 3 * coeff (m + 1) (Y ^ 2) +
                (y (m + 1) + 6 * y m) = 0 := by
          have hne2 : m + 1 ≠ 2 := h2
          rw [map_add, map_add, map_add,
            show (36 : PowerSeries ℤ) = ((36 : ℕ) : PowerSeries ℤ) from rfl, coeff_natCast_mul,
            show (3 : PowerSeries ℤ) = ((3 : ℕ) : PowerSeries ℤ) from rfl, coeff_natCast_mul,
            show (6 : PowerSeries ℤ) = ((6 : ℕ) : PowerSeries ℤ) from rfl, coeff_natCast_mul,
            coeff_succ_X_mul', coeff_X_pow, coeff_Y, coeff_Y] at hY
          simpa [hne2] using hY
        have hpar : Even (y (m + 1)) ↔ Even (coeff (m + 1) (Y ^ 2)) := by
          have hsub : y (m + 1) =
              -(36 * coeff (m + 1) (Y ^ 3) + 6 * y m + 2 * coeff (m + 1) (Y ^ 2)) -
                coeff (m + 1) (Y ^ 2) := by linarith
          rw [hsub]
          have hEv : Even (-(36 * coeff (m + 1) (Y ^ 3) + 6 * y m + 2 * coeff (m + 1) (Y ^ 2))) := by
            refine ⟨-(18 * coeff (m + 1) (Y ^ 3) + 3 * y m + coeff (m + 1) (Y ^ 2)), ?_⟩
            ring
          rw [Int.even_sub, iff_true_intro hEv, true_iff]
        have hsq_even : Even (coeff (m + 1) (Y ^ 2)) ↔
            if (m + 1) % 2 = 0 then Even (y ((m + 1) / 2)) else True := by
          rw [sq, coeff_mul]
          simpa [coeff_Y] using sum_antidiagonal_self_mod_two y (m + 1)
        have hodd_iff : Odd (y (m + 1)) ↔ ¬ Even (y (m + 1)) := by
          rw [Int.not_even_iff_odd]
        rw [hodd_iff, hpar, hsq_even]
        by_cases hmod : (m + 1) % 2 = 0
        · rw [if_pos hmod, Int.not_even_iff_odd]
          have hhalf_ge : 1 ≤ (m + 1) / 2 := by omega
          have hhalf_lt : (m + 1) / 2 < m + 1 := by omega
          rw [ih ((m + 1) / 2) hhalf_lt hhalf_ge]
          constructor
          · rintro ⟨k, hk, heq⟩
            refine ⟨k + 1, by omega, ?_⟩
            rw [pow_succ']
            omega
          · rintro ⟨k, hk, heq⟩
            have hk2 : 2 ≤ k := by
              by_contra hlt
              have hk1 : k = 1 := by omega
              rw [hk1] at heq
              omega
            refine ⟨k - 1, by omega, ?_⟩
            have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
            omega
        · rw [if_neg hmod]
          simp only [not_true_eq_false, false_iff, not_exists, not_and]
          intro k hk heq
          have hpow : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
          rw [← heq] at hpow
          omega

end OMA.S_oeis_a144637_integrality_parity_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a144637_integrality_parity.main := by
  refine ⟨⟨OMA.S_oeis_a144637_integrality_parity_Proof.A0,
    OMA.S_oeis_a144637_integrality_parity_Proof.isEgf_A0⟩, ?_⟩
  intro A hA n hn
  have hEq : A = OMA.S_oeis_a144637_integrality_parity_Proof.A0 :=
    OMA.S_oeis_a144637_integrality_parity_Proof.isEgf_unique hA
      OMA.S_oeis_a144637_integrality_parity_Proof.isEgf_A0
  refine ⟨OMA.S_oeis_a144637_integrality_parity_Proof.y n, ?_,
    OMA.S_oeis_a144637_integrality_parity_Proof.odd_y_iff n hn⟩
  rw [hEq, OMA.S_oeis_a144637_integrality_parity_Proof.coeff_A0]
  have h6 : (6 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h6]
