import OMAStatements.S_mo_173626
import Mathlib.Tactic.Ring

namespace OMA.S_mo_173626_Proof

open OMA.S_mo_173626

private lemma part1 (A B u : Int) :
    weierstrassDisc (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * weierstrassDisc A B ∧
    naiveHeight (u ^ 4 * A) (u ^ 6 * B) = u.natAbs ^ 12 * naiveHeight A B := by
  constructor
  · simp only [weierstrassDisc]; ring
  · simp only [naiveHeight, Int.natAbs_mul, Int.natAbs_pow]
    have h1 : 4 * (u.natAbs ^ 4 * A.natAbs) ^ 3 = u.natAbs ^ 12 * (4 * A.natAbs ^ 3) := by ring
    have h2 : 27 * (u.natAbs ^ 6 * B.natAbs) ^ 2 = u.natAbs ^ 12 * (27 * B.natAbs ^ 2) := by ring
    rw [h1, h2, ← Nat.mul_max_mul_left]

private lemma part2 (A B : Int) (hdisc : weierstrassDisc A B ≠ 0) :
    ∃ u : Nat, ∃ A0 B0 : Int,
      1 ≤ u ∧
      A = (u : Int) ^ 4 * A0 ∧
      B = (u : Int) ^ 6 * B0 ∧
      weierstrassDisc A0 B0 ≠ 0 ∧
      IsMinimalShort A0 B0 ∧
      naiveHeight A0 B0 ≤ naiveHeight A B := by
  suffices h : ∀ H : Nat, ∀ A B : Int, naiveHeight A B = H → weierstrassDisc A B ≠ 0 →
      ∃ u : Nat, ∃ A0 B0 : Int,
        1 ≤ u ∧ A = (u : Int) ^ 4 * A0 ∧ B = (u : Int) ^ 6 * B0 ∧
        weierstrassDisc A0 B0 ≠ 0 ∧ IsMinimalShort A0 B0 ∧ naiveHeight A0 B0 ≤ naiveHeight A B from
    h (naiveHeight A B) A B rfl hdisc
  intro H
  induction H using Nat.strongRecOn with
  | ind H ih =>
    intro A B hH hdisc
    by_cases hmin : IsMinimalShort A B
    · exact ⟨1, A, B, Nat.le_refl 1, by ring, by ring, hdisc, hmin, Nat.le_refl _⟩
    · simp only [IsMinimalShort, not_forall, not_not] at hmin
      rcases hmin with ⟨v, hv2, ⟨A', hA'⟩, ⟨B', hB'⟩⟩
      have hdisc' : weierstrassDisc A' B' ≠ 0 := by
        intro h0
        apply hdisc
        rw [hA', hB', (part1 A' B' (v : Int)).1, h0, mul_zero]
      have hHpos : 0 < naiveHeight A' B' := by
        by_contra h0
        have hH0 : naiveHeight A' B' = 0 := by omega
        have hA0 : A' = 0 := by
          have : 4 * A'.natAbs ^ 3 ≤ 0 := by
            rw [← hH0]; exact Nat.le_max_left _ _
          have : A'.natAbs ^ 3 = 0 := by omega
          exact Int.natAbs_eq_zero.mp (by
            by_contra h0
            have : 1 ≤ A'.natAbs ^ 3 := Nat.one_le_pow 3 _ (by omega)
            omega)
        have hB0 : B' = 0 := by
          have : 27 * B'.natAbs ^ 2 ≤ 0 := by
            rw [← hH0]; exact Nat.le_max_right _ _
          have : B'.natAbs ^ 2 = 0 := by omega
          exact Int.natAbs_eq_zero.mp (by
            by_contra h0
            have : 1 ≤ B'.natAbs ^ 2 := Nat.one_le_pow 2 _ (by omega)
            omega)
        apply hdisc'
        rw [hA0, hB0]
        rfl
      have hHrel : naiveHeight A B = v ^ 12 * naiveHeight A' B' := by
        rw [hA', hB', (part1 A' B' (v : Int)).2, Int.natAbs_natCast]
      have hv12 : 2 ≤ v ^ 12 := by
        have h2 : 2 ^ 12 ≤ v ^ 12 := Nat.pow_le_pow_left hv2 12
        omega
      have hHlt : naiveHeight A' B' < H := by
        rw [← hH, hHrel]
        have : 2 * naiveHeight A' B' ≤ v ^ 12 * naiveHeight A' B' :=
          Nat.mul_le_mul_right _ hv12
        omega
      rcases ih (naiveHeight A' B') hHlt A' B' rfl hdisc' with
        ⟨u', A0, B0, hu'1, hA0, hB0, hdisc0, hmin0, hHle0⟩
      refine ⟨v * u', A0, B0, ?_, ?_, ?_, hdisc0, hmin0, ?_⟩
      · have : 1 * 1 ≤ v * u' := Nat.mul_le_mul (by omega) hu'1
        omega
      · rw [hA', hA0]; push_cast; ring
      · rw [hB', hB0]; push_cast; ring
      · omega

private lemma part3 (t : Int) :
    weierstrassDisc (-3 * t ^ 2) (2 * t ^ 3) = 0 ∧
    naiveHeight (-3 * t ^ 2) (2 * t ^ 3) = 108 * t.natAbs ^ 6 := by
  constructor
  · simp only [weierstrassDisc]; ring
  · simp only [naiveHeight, Int.natAbs_mul, Int.natAbs_pow]
    have h1 : 4 * ((-3 : Int).natAbs * t.natAbs ^ 2) ^ 3 = 108 * t.natAbs ^ 6 := by
      change 4 * (3 * t.natAbs ^ 2) ^ 3 = 108 * t.natAbs ^ 6; ring
    have h2 : 27 * ((2 : Int).natAbs * t.natAbs ^ 3) ^ 2 = 108 * t.natAbs ^ 6 := by
      change 27 * (2 * t.natAbs ^ 3) ^ 2 = 108 * t.natAbs ^ 6; ring
    rw [h1, h2, Nat.max_self]

private lemma part4 (p : Nat) (hp : 2 ≤ p) (S : List (Nat × Nat)) :
    (∀ k : Nat, p ^ k * countGe k S ≤ selmerMoment p S) ∧
    (p ^ 2 - 1) * countGe 2 S + S.length ≤ selmerMoment p S := by
  constructor
  · intro k
    induction S with
    | nil => simp [countGe, selmerMoment]
    | cons x xs ih =>
      rcases x with ⟨ra, ran⟩
      simp only [countGe, selmerMoment]
      split
      · rename_i hkra
        have hpow : p ^ k ≤ p ^ ra := Nat.pow_le_pow_right (by omega) hkra
        rw [Nat.mul_add, Nat.mul_one]
        omega
      · rw [Nat.mul_add, Nat.mul_zero, Nat.zero_add]
        omega
  · induction S with
    | nil => simp [countGe, selmerMoment]
    | cons x xs ih =>
      rcases x with ⟨ra, ran⟩
      simp only [countGe, selmerMoment, List.length_cons]
      have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (by omega)
      split
      · rename_i h2ra
        have hpow : p ^ 2 ≤ p ^ ra := Nat.pow_le_pow_right (by omega) h2ra
        rw [Nat.mul_add, Nat.mul_one]
        omega
      · have h1 : 1 ≤ p ^ ra := Nat.one_le_pow ra p (by omega)
        rw [Nat.mul_add, Nat.mul_zero, Nat.zero_add]
        omega

private lemma selmer_lower_eq (p r : Nat) (hp : 2 ≤ p) (hr : 2 ≤ r) (S : List (Nat × Nat)) :
    countParity 0 S + p * countParity 1 S + (p ^ r - p ^ (r % 2)) * countEq r S ≤
      selmerMoment p S := by
  have hpr : p ^ (r % 2) ≤ p ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  induction S with
  | nil => simp [countParity, countEq, selmerMoment]
  | cons x xs ih =>
    rcases x with ⟨ra, ran⟩
    simp only [countParity, countEq, selmerMoment]
    have hpar : ra % 2 = 0 ∨ ra % 2 = 1 := by omega
    by_cases heq : ra = r ∧ ran = r
    · rcases heq with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rcases hpar with h0 | h1
      · rw [if_pos h0, if_neg (by omega)]
        rw [h0, pow_zero] at hpr ih ⊢
        rw [Nat.mul_add, Nat.mul_zero, Nat.mul_add, Nat.mul_one]
        omega
      · rw [if_neg (by omega), if_pos h1]
        rw [h1, pow_one] at hpr ih ⊢
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
        omega
    · rw [if_neg heq, Nat.zero_add]
      rcases hpar with h0 | h1
      · rw [if_pos h0, if_neg (by omega)]
        have h1pow : 1 ≤ p ^ ra := Nat.one_le_pow ra p (by omega)
        rw [Nat.mul_add, Nat.mul_zero, Nat.zero_add]
        omega
      · rw [if_neg (by omega), if_pos h1]
        have hppow : p ≤ p ^ ra := by
          calc
            p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ ra := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.mul_add, Nat.mul_one]
        omega

private lemma selmer_lower_ge2 (p : Nat) (hp : 2 ≤ p) (S : List (Nat × Nat)) :
    countParity 0 S + p * countParity 1 S + (p ^ 2 - 1) * countGe 2 S ≤
      selmerMoment p S := by
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (by omega)
  have hp3 : p + (p ^ 2 - 1) ≤ p ^ 3 := by
    have h1 : p ^ 3 = p * p ^ 2 := by ring
    have h2 : 2 * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hp
    have h3 : p ≤ p ^ 2 := by
      calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  induction S with
  | nil => simp [countParity, countGe, selmerMoment]
  | cons x xs ih =>
    rcases x with ⟨ra, ran⟩
    simp only [countParity, countGe, selmerMoment]
    have hpar : ra % 2 = 0 ∨ ra % 2 = 1 := by omega
    by_cases h2 : 2 ≤ ra
    · rw [if_pos h2]
      rcases hpar with h0 | h1
      · rw [if_pos h0, if_neg (by omega)]
        have hpow : p ^ 2 ≤ p ^ ra := Nat.pow_le_pow_right (by omega) h2
        rw [Nat.mul_add, Nat.mul_zero, Nat.zero_add, Nat.mul_add, Nat.mul_one]
        omega
      · rw [if_neg (by omega), if_pos h1]
        have hpow : p ^ 3 ≤ p ^ ra := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
        omega
    · rw [if_neg h2, Nat.zero_add]
      rcases hpar with h0 | h1
      · rw [if_pos h0, if_neg (by omega)]
        have h1pow : 1 ≤ p ^ ra := Nat.one_le_pow ra p (by omega)
        rw [Nat.mul_add, Nat.mul_zero, Nat.zero_add]
        omega
      · rw [if_neg (by omega), if_pos h1]
        have hppow : p ≤ p ^ ra := by
          calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ ra := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.mul_add, Nat.mul_one]
        omega

private lemma part5 (p r : Nat) (hp : 2 ≤ p) (hr : 2 ≤ r) (S : List (Nat × Nat))
    (h0 : 2 * countParity 0 S = S.length) (h1 : 2 * countParity 1 S = S.length)
    (hmom : selmerMoment p S ≤ (p + 1) * S.length) :
    2 * (p ^ r - p ^ (r % 2)) * countEq r S ≤ (p + 1) * S.length ∧
    2 * (p ^ 2 - 1) * countGe 2 S ≤ (p + 1) * S.length := by
  have hsum : 2 * (countParity 0 S + p * countParity 1 S) = (p + 1) * S.length := by
    calc
      2 * (countParity 0 S + p * countParity 1 S)
          = 2 * countParity 0 S + p * (2 * countParity 1 S) := by ring
      _ = S.length + p * S.length := by rw [h0, h1]
      _ = (p + 1) * S.length := by ring
  constructor
  · have hlow := Nat.mul_le_mul_left 2 (selmer_lower_eq p r hp hr S)
    have hL : 2 * (countParity 0 S + p * countParity 1 S + (p ^ r - p ^ (r % 2)) * countEq r S) =
        (p + 1) * S.length + 2 * (p ^ r - p ^ (r % 2)) * countEq r S := by
      rw [Nat.mul_add, hsum]; ring
    omega
  · have hlow := Nat.mul_le_mul_left 2 (selmer_lower_ge2 p hp S)
    have hL : 2 * (countParity 0 S + p * countParity 1 S + (p ^ 2 - 1) * countGe 2 S) =
        (p + 1) * S.length + 2 * (p ^ 2 - 1) * countGe 2 S := by
      rw [Nat.mul_add, hsum]; ring
    omega

private lemma countEq_append (r : Nat) (l₁ l₂ : List (Nat × Nat)) :
    countEq r (l₁ ++ l₂) = countEq r l₁ + countEq r l₂ := by
  induction l₁ with
  | nil => simp [countEq]
  | cons x xs ih =>
    rcases x with ⟨a, b⟩
    simp only [List.cons_append, countEq, ih]
    omega

private lemma countParity_append (b : Nat) (l₁ l₂ : List (Nat × Nat)) :
    countParity b (l₁ ++ l₂) = countParity b l₁ + countParity b l₂ := by
  induction l₁ with
  | nil => simp [countParity]
  | cons x xs ih =>
    rcases x with ⟨a, c⟩
    simp only [List.cons_append, countParity, ih]
    omega

private lemma selmerMoment_append (p : Nat) (l₁ l₂ : List (Nat × Nat)) :
    selmerMoment p (l₁ ++ l₂) = selmerMoment p l₁ + selmerMoment p l₂ := by
  induction l₁ with
  | nil => simp [selmerMoment]
  | cons x xs ih =>
    rcases x with ⟨a, c⟩
    simp only [List.cons_append, selmerMoment, ih]
    omega

private lemma countEq_replicate (r n a b : Nat) :
    countEq r (List.replicate n (a, b)) = if a = r ∧ b = r then n else 0 := by
  induction n with
  | zero => simp [countEq]
  | succ n ih =>
    simp only [List.replicate_succ, countEq, ih]
    split <;> omega

private lemma countParity_replicate (b n a c : Nat) :
    countParity b (List.replicate n (a, c)) = if a % 2 = b then n else 0 := by
  induction n with
  | zero => simp [countParity]
  | succ n ih =>
    simp only [List.replicate_succ, countParity, ih]
    split <;> omega

private lemma selmerMoment_replicate (p n a c : Nat) :
    selmerMoment p (List.replicate n (a, c)) = n * p ^ a := by
  induction n with
  | zero => simp [selmerMoment]
  | succ n ih =>
    simp only [List.replicate_succ, selmerMoment, ih]
    ring

private lemma part6 (p r : Nat) (hp : 2 ≤ p) (hr : 2 ≤ r) :
    ∃ S : List (Nat × Nat),
      0 < S.length ∧
      2 * countParity 0 S = S.length ∧
      2 * countParity 1 S = S.length ∧
      selmerMoment p S ≤ (p + 1) * S.length ∧
      0 < countEq r S ∧
      2 * (p ^ r - p ^ (r % 2)) * countEq r S = (p + 1) * S.length := by
  let b := r % 2
  let M := p ^ r - p ^ b
  have hMge : p + 1 ≤ M := by
    have h1 : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr
    by_cases hb : b = 0
    · have : p ^ b = 1 := by rw [hb, pow_zero]
      have hp2 : p + 2 ≤ p ^ 2 := by
        have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp
        have : p ^ 2 = p * p := by ring
        omega
      omega
    · have hr3 : 3 ≤ r := by omega
      have hb1 : b = 1 := by omega
      have : p ^ b = p := by rw [hb1, pow_one]
      have hp3 : p ^ 3 ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr3
      have h2p : 2 * p + 1 ≤ p ^ 3 := by
        have h1' : 4 * p ≤ p ^ 3 := by
          have : 4 ≤ p ^ 2 := by
            have : 2 * 2 ≤ p * p := Nat.mul_le_mul hp hp
            have : p ^ 2 = p * p := by ring
            omega
          have : 4 * p ≤ p ^ 2 * p := Nat.mul_le_mul_right p this
          have : p ^ 3 = p ^ 2 * p := by ring
          omega
        omega
      omega
  let S : List (Nat × Nat) :=
    List.replicate (p + 1) (r, r) ++
    List.replicate (M - (p + 1)) (b, b) ++
    List.replicate M (1 - b, 1 - b)
  have hlen : S.length = 2 * M := by
    simp only [S, List.length_append, List.length_replicate]
    omega
  have hpar0 : countParity 0 S = M := by
    simp only [S, countParity_append, countParity_replicate]
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with h0 | h1
    · have hr0 : r % 2 = 0 := h0
      simp only [hr0, h0, Nat.sub_zero, Nat.zero_mod, Nat.one_mod, ↓reduceIte,
        show (1 : Nat) ≠ 0 by omega]
      omega
    · have hr1 : r % 2 = 1 := h1
      simp only [hr1, h1, Nat.sub_self, Nat.zero_mod, Nat.one_mod, ↓reduceIte,
        show (1 : Nat) ≠ 0 by omega]
      omega
  have hpar1 : countParity 1 S = M := by
    simp only [S, countParity_append, countParity_replicate]
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with h0 | h1
    · have hr0 : r % 2 = 0 := h0
      simp only [hr0, h0, Nat.sub_zero, Nat.zero_mod, Nat.one_mod, ↓reduceIte,
        show (0 : Nat) ≠ 1 by omega]
      omega
    · have hr1 : r % 2 = 1 := h1
      simp only [hr1, h1, Nat.sub_self, Nat.zero_mod, Nat.one_mod, ↓reduceIte,
        show (0 : Nat) ≠ 1 by omega]
      omega
  have hceq : countEq r S = p + 1 := by
    simp only [S, countEq_append, countEq_replicate, and_self, ↓reduceIte,
      show b ≠ r by omega, show 1 - b ≠ r by omega]
  have hmom : selmerMoment p S = (p + 1) * (2 * M) := by
    simp only [S, selmerMoment_append, selmerMoment_replicate]
    have hpb : p ^ b + p ^ (1 - b) = p + 1 := by
      have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with h0 | h1
      · rw [h0]; simp; ring
      · rw [h1]; simp
    have hpr : p ^ b ≤ p ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    have hMdef : M + p ^ b = p ^ r := by omega
    have hZ : (((p + 1) * p ^ r + (M - (p + 1)) * p ^ b + M * p ^ (1 - b) : Nat) : Int) =
        (((p + 1) * (2 * M) : Nat) : Int) := by
      have h1 : ((M - (p + 1) : Nat) : Int) = (M : Int) - ((p : Int) + 1) := by omega
      have h2 : (p ^ r : Int) = (M : Int) + (p ^ b : Int) := by exact_mod_cast hMdef.symm
      have h3 : (p ^ b : Int) + (p ^ (1 - b) : Int) = (p : Int) + 1 := by exact_mod_cast hpb
      push_cast
      rw [h1, h2]
      have h4 : (p ^ (1 - b) : Int) = (p : Int) + 1 - (p ^ b : Int) := by omega
      rw [h4]
      ring
    exact_mod_cast hZ
  refine ⟨S, by omega, by omega, by omega, by rw [hmom, hlen], by omega, ?_⟩
  rw [hceq, hlen]
  ring

private lemma part7 (r : Nat) (hr : 2 ≤ r) (P : List Nat) (hP : ∀ p ∈ P, 2 ≤ p) :
    ∃ S : List (Nat × Nat),
      0 < S.length ∧
      2 * countParity 0 S = S.length ∧
      2 * countParity 1 S = S.length ∧
      0 < countEq r S ∧
      ∀ p ∈ P, selmerMoment p S ≤ (p + 1) * S.length := by
  let b := r % 2
  let M : Nat := 1 + P.foldr (fun p acc => p ^ r + acc) 0
  have hMge : ∀ p ∈ P, p ^ r ≤ M := by
    have hfold : ∀ (L : List Nat), ∀ p ∈ L, p ^ r ≤ L.foldr (fun q acc => q ^ r + acc) 0 := by
      intro L
      induction L with
      | nil => intro p hp; simp at hp
      | cons q qs ih =>
        intro p hp
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hp with rfl | hp'
        · omega
        · have := ih p hp'; omega
    intro p hp
    have := hfold P p hp
    omega
  let S : List (Nat × Nat) :=
    List.replicate 1 (r, r) ++
    List.replicate (M - 1) (b, b) ++
    List.replicate M (1 - b, 1 - b)
  have hlen : S.length = 2 * M := by
    simp only [S, List.length_append, List.length_replicate]
    omega
  have hpar0 : countParity 0 S = M := by
    simp only [S, countParity_append, countParity_replicate]
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with h0 | h1
    · have hr0 : r % 2 = 0 := h0
      simp only [hr0, h0, Nat.sub_zero, Nat.zero_mod, Nat.one_mod, ↓reduceIte,
        show (1 : Nat) ≠ 0 by omega]
      omega
    · have hr1 : r % 2 = 1 := h1
      simp only [hr1, h1, Nat.sub_self, Nat.zero_mod, Nat.one_mod, ↓reduceIte,
        show (1 : Nat) ≠ 0 by omega]
      omega
  have hpar1 : countParity 1 S = M := by
    simp only [S, countParity_append, countParity_replicate]
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with h0 | h1
    · have hr0 : r % 2 = 0 := h0
      simp only [hr0, h0, Nat.sub_zero, Nat.zero_mod, Nat.one_mod, ↓reduceIte,
        show (0 : Nat) ≠ 1 by omega]
      omega
    · have hr1 : r % 2 = 1 := h1
      simp only [hr1, h1, Nat.sub_self, Nat.zero_mod, Nat.one_mod, ↓reduceIte,
        show (0 : Nat) ≠ 1 by omega]
      omega
  have hceq : countEq r S = 1 := by
    simp only [S, countEq_append, countEq_replicate, and_self, ↓reduceIte,
      show b ≠ r by omega, show 1 - b ≠ r by omega]
  refine ⟨S, by omega, by omega, by omega, by omega, ?_⟩
  intro p hp
  have hp2 : 2 ≤ p := hP p hp
  have hprM : p ^ r ≤ M := hMge p hp
  simp only [S, selmerMoment_append, selmerMoment_replicate, one_mul]
  rw [hlen]
  have hpb : p ^ b + p ^ (1 - b) = p + 1 := by
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with h0 | h1
    · rw [h0]; simp; ring
    · rw [h1]; simp
  have h1 : (M - 1) * p ^ b + M * p ^ (1 - b) ≤ M * (p + 1) := by
    calc
      (M - 1) * p ^ b + M * p ^ (1 - b)
          ≤ M * p ^ b + M * p ^ (1 - b) := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      _ = M * (p ^ b + p ^ (1 - b)) := (Nat.mul_add _ _ _).symm
      _ = M * (p + 1) := by rw [hpb]
  have h2 : M + M * (p + 1) ≤ (p + 1) * (2 * M) := by
    have hM1 : M ≤ M * (p + 1) := Nat.le_mul_of_pos_right M (by omega)
    have hR : (p + 1) * (2 * M) = M * (p + 1) + M * (p + 1) := by ring
    omega
  omega

private lemma part8 (p D : Nat) (hp : 2 ≤ p) (hD : 1 ≤ D) :
    ∃ R : Nat, ∀ S : List (Nat × Nat),
      0 < S.length →
      selmerMoment p S ≤ (p + 1) * S.length →
      D * countGe R S < S.length := by
  let R := D * (p + 1) + 1
  have hR : D * (p + 1) < p ^ R := by
    have h2 : R < 2 ^ R := Nat.lt_two_pow_self
    have hpR : 2 ^ R ≤ p ^ R := Nat.pow_le_pow_left hp R
    omega
  refine ⟨R, fun S hS hmom => ?_⟩
  have hmarkov := (part4 p hp S).1 R
  by_cases hc : countGe R S = 0
  · rw [hc, Nat.mul_zero]; exact hS
  · have h1 : (D * (p + 1)) * countGe R S < p ^ R * countGe R S :=
      Nat.mul_lt_mul_of_pos_right hR (by omega)
    have h2 : (p + 1) * (D * countGe R S) < (p + 1) * S.length := by
      have hL : (p + 1) * (D * countGe R S) = (D * (p + 1)) * countGe R S := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left h2

end OMA.S_mo_173626_Proof

theorem OMA.solution : type_of% @OMA.S_mo_173626.main :=
  ⟨OMA.S_mo_173626_Proof.part1,
   OMA.S_mo_173626_Proof.part2,
   OMA.S_mo_173626_Proof.part3,
   OMA.S_mo_173626_Proof.part4,
   OMA.S_mo_173626_Proof.part5,
   OMA.S_mo_173626_Proof.part6,
   OMA.S_mo_173626_Proof.part7,
   OMA.S_mo_173626_Proof.part8⟩
