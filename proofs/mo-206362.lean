import OMAStatements.S_mo_206362

namespace OMA.S_mo_206362

-- ============================================================================
-- Section 0: Minimal Field Helpers (only Mathlib.Algebra.Field.Defs imported)
-- ============================================================================

section FieldHelpers

private lemma field_one_ne_zero {K : Type} [Field K] : (1 : K) ≠ 0 := by
  intro h
  have ⟨a, b, hab⟩ := exists_pair_ne K
  apply hab
  calc a = a * 1 := (mul_one a).symm
    _ = a * 0 := by rw [h]
    _ = 0 := mul_zero a
    _ = b * 0 := (mul_zero b).symm
    _ = b * 1 := by rw [← h]
    _ = b := mul_one b

private lemma field_inv_mul_cancel {K : Type} [Field K] {a : K} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel₀ ha]

private lemma field_one_zpow {K : Type} [Field K] (k : Int) : (1 : K) ^ k = 1 := by
  cases k with
  | ofNat n => change (1 : K) ^ (n : Int) = 1; rw [zpow_natCast, one_pow]
  | negSucc n =>
    rw [zpow_negSucc, one_pow]
    have h := mul_inv_cancel₀ (field_one_ne_zero (K := K))
    rw [one_mul] at h
    exact h
private lemma field_mul_left_cancel {K : Type} [Field K] {a b c : K} (ha : a ≠ 0)
    (h : a * b = a * c) : b = c := by
  calc b = 1 * b := (one_mul b).symm
    _ = (a⁻¹ * a) * b := by rw [field_inv_mul_cancel ha]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ * (a * c) := by rw [h]
    _ = (a⁻¹ * a) * c := (mul_assoc _ _ _).symm
    _ = 1 * c := by rw [field_inv_mul_cancel ha]
    _ = c := one_mul c

private lemma field_mul_right_cancel {K : Type} [Field K] {a b c : K} (hc : c ≠ 0)
    (h : a * c = b * c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact field_mul_left_cancel hc h

private lemma field_mul_ne_zero {K : Type} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  intro h
  apply hb
  exact field_mul_left_cancel ha (h.trans (mul_zero a).symm)

private lemma field_pow_ne_zero {K : Type} [Field K] {a : K} (ha : a ≠ 0) (n : Nat) :
    a ^ n ≠ 0 := by
  induction n with
  | zero => rw [pow_zero]; exact field_one_ne_zero
  | succ n ih => rw [pow_succ]; exact field_mul_ne_zero ih ha

private lemma field_inv_ne_zero {K : Type} [Field K] {a : K} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have := mul_inv_cancel₀ ha
  rw [h, mul_zero] at this
  exact field_one_ne_zero this.symm

private lemma field_inv_pow {K : Type} [Field K] {a : K} (ha : a ≠ 0) (n : Nat) :
    (a⁻¹) ^ n = (a ^ n)⁻¹ := by
  apply field_mul_right_cancel (field_pow_ne_zero ha n)
  rw [field_inv_mul_cancel (field_pow_ne_zero ha n)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc (a⁻¹) ^ n * a⁻¹ * (a ^ n * a)
        = ((a⁻¹) ^ n * a ^ n) * (a⁻¹ * a) := by
          rw [mul_assoc, ← mul_assoc a⁻¹, mul_comm a⁻¹ (a ^ n), mul_assoc, ← mul_assoc]
      _ = 1 * 1 := by rw [ih, field_inv_mul_cancel ha]
      _ = 1 := mul_one 1

private lemma field_zpow_ne_zero {K : Type} [Field K] {a : K} (ha : a ≠ 0) (k : Int) :
    a ^ k ≠ 0 := by
  cases k with
  | ofNat n => change a ^ (n : Int) ≠ 0; rw [zpow_natCast]; exact field_pow_ne_zero ha n
  | negSucc n =>
    rw [zpow_negSucc]
    exact field_inv_ne_zero (field_pow_ne_zero ha (n + 1))

private lemma field_zpow_succ {K : Type} [Field K] {a : K} (ha : a ≠ 0) (k : Int) :
    a ^ (k + 1) = a ^ k * a := by
  cases k with
  | ofNat n =>
    change a ^ ((n + 1 : Nat) : Int) = a ^ (n : Int) * a
    rw [zpow_natCast, zpow_natCast, pow_succ]
  | negSucc n =>
    cases n with
    | zero =>
      change a ^ (0 : Int) = a ^ (Int.negSucc 0) * a
      rw [zpow_zero, zpow_negSucc, pow_one, field_inv_mul_cancel ha]
    | succ m =>
      change a ^ (Int.negSucc m) = a ^ (Int.negSucc (m + 1)) * a
      rw [zpow_negSucc, zpow_negSucc]
      apply field_mul_right_cancel (field_pow_ne_zero ha (m + 1))
      rw [field_inv_mul_cancel (field_pow_ne_zero ha (m + 1)), mul_assoc, mul_comm a, ← pow_succ,
        field_inv_mul_cancel (field_pow_ne_zero ha (m + 2))]

private lemma field_zpow_pred {K : Type} [Field K] {a : K} (ha : a ≠ 0) (k : Int) :
    a ^ (k - 1) = a ^ k * a⁻¹ := by
  apply field_mul_right_cancel ha
  rw [mul_assoc, field_inv_mul_cancel ha, mul_one, ← field_zpow_succ ha (k - 1)]
  congr 1; omega

private lemma field_zpow_add {K : Type} [Field K] {a : K} (ha : a ≠ 0) (m n : Int) :
    a ^ (m + n) = a ^ m * a ^ n := by
  cases n with
  | ofNat n =>
    induction n with
    | zero =>
      change a ^ (m + 0) = a ^ m * a ^ (0 : Int)
      rw [Int.add_zero, zpow_zero, mul_one]
    | succ k ih =>
      have h2 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
      have h1 : m + Int.ofNat (k + 1) = (m + Int.ofNat k) + 1 := by rw [h2, Int.add_assoc]
      rw [h1, field_zpow_succ ha, ih, h2, field_zpow_succ ha, mul_assoc]
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : m + Int.negSucc 0 = m - 1 := by omega
      rw [h1, field_zpow_pred ha, zpow_negSucc, pow_one]
    | succ k ih =>
      have h1 : m + Int.negSucc (k + 1) = (m + Int.negSucc k) - 1 := by omega
      have h2 : Int.negSucc (k + 1) = Int.negSucc k - 1 := by omega
      rw [h1, field_zpow_pred ha, ih, h2, field_zpow_pred ha, mul_assoc]

private lemma field_zpow_neg {K : Type} [Field K] {a : K} (ha : a ≠ 0) (k : Int) :
    a ^ (-k) = (a ^ k)⁻¹ := by
  apply field_mul_right_cancel (field_zpow_ne_zero ha k)
  rw [← field_zpow_add ha, Int.add_left_neg, zpow_zero, field_inv_mul_cancel (field_zpow_ne_zero ha k)]

private lemma field_inv_zpow {K : Type} [Field K] {a : K} (ha : a ≠ 0) (k : Int) :
    (a⁻¹) ^ k = (a ^ k)⁻¹ := by
  cases k with
  | ofNat n =>
    change (a⁻¹) ^ (n : Int) = (a ^ (n : Int))⁻¹
    rw [zpow_natCast, zpow_natCast, field_inv_pow ha n]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, field_inv_pow ha (n + 1)]

private lemma field_zpow_mul {K : Type} [Field K] {a : K} (ha : a ≠ 0) (m n : Int) :
    a ^ (m * n) = (a ^ m) ^ n := by
  cases n with
  | ofNat n =>
    induction n with
    | zero =>
      change a ^ (m * 0) = (a ^ m) ^ (0 : Int)
      rw [Int.mul_zero, zpow_zero, zpow_zero]
    | succ k ih =>
      have h2 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
      have h1 : m * Int.ofNat (k + 1) = m * Int.ofNat k + m := by
        rw [h2, Int.mul_add, Int.mul_one]
      rw [h1, field_zpow_add ha, ih, h2, field_zpow_succ (field_zpow_ne_zero ha m)]
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : m * Int.negSucc 0 = -m := by omega
      rw [h1, field_zpow_neg ha, zpow_negSucc, pow_one]
    | succ k ih =>
      have h1 : m * Int.negSucc (k + 1) = m * Int.negSucc k + (-m) := by
        rw [show Int.negSucc (k + 1) = Int.negSucc k + (-1) by omega, Int.mul_add]
        congr 1; omega
      have h2 : Int.negSucc (k + 1) = Int.negSucc k - 1 := by omega
      rw [h1, field_zpow_add ha, ih, field_zpow_neg ha, h2, field_zpow_pred (field_zpow_ne_zero ha m)]

end FieldHelpers

-- ============================================================================
-- Section 1: finSum & Laurent Series Helpers
-- ============================================================================

section LaurentHelpers

private lemma finSum_zero {K : Type} [Field K] (N : Nat) :
    finSum N (fun _ => (0 : K)) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

private lemma finSum_congr {K : Type} [Field K] {N : Nat} {F G : Nat → K}
    (h : ∀ j, j < N → F j = G j) : finSum N F = finSum N G := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

private lemma finSum_eq_zero {K : Type} [Field K] {N : Nat} {F : Nat → K}
    (h : ∀ j, j < N → F j = 0) : finSum N F = 0 := by
  rw [finSum_congr h, finSum_zero]

private lemma finSum_single {K : Type} [Field K] {N j₀ : Nat} {F : Nat → K}
    (hj₀ : j₀ < N) (h : ∀ j, j < N → j ≠ j₀ → F j = 0) :
    finSum N F = F j₀ := by
  induction N with
  | zero => exact absurd hj₀ (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [finSum]
    by_cases hne : n = j₀
    · subst hne
      rw [finSum_eq_zero (fun j hj => h j (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj)), zero_add]
    · rw [ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj₀) (Ne.symm hne))
        (fun j hj hjn => h j (Nat.lt_succ_of_lt hj) hjn),
        h n (Nat.lt_succ_self n) hne, add_zero]

private lemma finSum_mul_left {K : Type} [Field K] (c : K) (N : Nat) (F : Nat → K) :
    c * finSum N F = finSum N (fun j => c * F j) := by
  induction N with
  | zero => simp [finSum]
  | succ n ih => simp [finSum, mul_add, ih]

private lemma finSum_add {K : Type} [Field K] (N : Nat) (F G : Nat → K) :
    finSum N (fun j => F j + G j) = finSum N F + finSum N G := by
  induction N with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (finSum n G), add_assoc]

private lemma finSum_shift {K : Type} [Field K] (a b : Nat) (F : Nat → K) :
    finSum (a + b) F = finSum a F + finSum b (fun j => F (a + j)) := by
  induction b with
  | zero => simp [finSum]
  | succ b ih =>
    rw [Nat.add_succ, finSum, ih, finSum, add_assoc]

private lemma finSum_rev {K : Type} [Field K] (N : Nat) (F : Nat → K) :
    finSum N F = finSum N (fun j => F (N - 1 - j)) := by
  induction N generalizing F with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [finSum]
    | succ m =>
      have h1 : finSum (m + 2) F = F 0 + finSum (m + 1) (fun j => F (j + 1)) := by
        have hs := finSum_shift 1 (m + 1) F
        have hm2 : m + 2 = 1 + (m + 1) := by omega
        rw [hm2, hs, show finSum 1 F = F 0 from zero_add (F 0)]
        congr 1
        apply finSum_congr
        intro j _; congr 1; omega
      rw [h1]
      have hrhs : finSum (m + 2) (fun j => F (m + 2 - 1 - j)) =
          finSum (m + 1) (fun j => F (m + 2 - 1 - j)) + F (m + 2 - 1 - (m + 1)) := rfl
      rw [hrhs]
      have hlast : F (m + 2 - 1 - (m + 1)) = F 0 := by congr 1; omega
      rw [hlast, add_comm (F 0)]
      congr 1
      rw [ih (fun j => F (j + 1))]
      apply finSum_congr
      intro j hj
      congr 1; omega

private lemma laurentMul_comm {K : Type} [Field K] (f g : LaurentSeries K) :
    laurentEq (laurentMul f g) (laurentMul g f) := by
  intro k
  dsimp only [laurentMul]
  by_cases hlt : k < f.bound + g.bound
  · have hlt' : k < g.bound + f.bound := by omega
    rw [if_pos hlt, if_pos hlt']
  · have hlt' : ¬ k < g.bound + f.bound := by omega
    rw [if_neg hlt, if_neg hlt']
    have hN : (k - (f.bound + g.bound)).toNat = (k - (g.bound + f.bound)).toNat := by
      congr 1; omega
    rw [hN]
    rw [finSum_rev]
    apply finSum_congr
    intro j hj
    rw [mul_comm]
    have hge : f.bound + g.bound ≤ k := Int.not_lt.mp hlt
    have h1 : f.bound + ((k - (g.bound + f.bound)).toNat + 1 - 1 - j : Nat) =
        k - (g.bound + (j : Int)) := by omega
    have h2 : k - (f.bound + ((k - (g.bound + f.bound)).toNat + 1 - 1 - j : Nat)) =
        g.bound + (j : Int) := by omega
    rw [h2, h1]

private lemma laurentMul_coeff_eq {K : Type} [Field K] (f g : LaurentSeries K)
    (bf bg : Int) (hbf : ∀ k, k < bf → f.coeff k = 0) (hbg : ∀ k, k < bg → g.coeff k = 0)
    (k : Int) :
    (laurentMul f g).coeff k =
      if k < bf + bg then 0
      else finSum ((k - (bf + bg)).toNat + 1)
        (fun j => f.coeff (bf + (j : Int)) * g.coeff (k - (bf + (j : Int)))) := by
  -- Express both sides using a common lower bound B = min f.bound bf, C = min g.bound bg
  have hgen : ∀ (b1 b2 : Int), b1 ≤ b2 →
      (∀ t, t < b2 → f.coeff t = 0) →
      (∀ (c : Int), (∀ t, t < c → g.coeff t = 0) →
        (if k < b1 + c then (0 : K)
         else finSum ((k - (b1 + c)).toNat + 1)
           (fun j => f.coeff (b1 + (j : Int)) * g.coeff (k - (b1 + (j : Int))))) =
        (if k < b2 + c then 0
         else finSum ((k - (b2 + c)).toNat + 1)
           (fun j => f.coeff (b2 + (j : Int)) * g.coeff (k - (b2 + (j : Int)))))) := by
    intro b1 b2 hle hb2 c hc
    by_cases hk2 : k < b2 + c
    · rw [if_pos hk2]
      by_cases hk1 : k < b1 + c
      · rw [if_pos hk1]
      · rw [if_neg hk1]
        apply finSum_eq_zero
        intro j hj
        by_cases hlt : b1 + (j : Int) < b2
        · rw [hb2 _ hlt, zero_mul]
        · have : k - (b1 + (j : Int)) < c := by omega
          rw [hc _ this, mul_zero]
    · have hk1 : ¬ k < b1 + c := by omega
      rw [if_neg hk1, if_neg hk2]
      let d : Nat := (b2 - b1).toNat
      have hd : b1 + (d : Int) = b2 := by omega
      have hsplit : (k - (b1 + c)).toNat + 1 = d + ((k - (b2 + c)).toNat + 1) := by omega
      rw [hsplit, finSum_shift]
      have hz : finSum d (fun j => f.coeff (b1 + (j : Int)) * g.coeff (k - (b1 + (j : Int)))) = 0 := by
        apply finSum_eq_zero
        intro j hj
        have : b1 + (j : Int) < b2 := by omega
        rw [hb2 _ this, zero_mul]
      rw [hz, zero_add]
      apply finSum_congr
      intro j _
      have : b1 + ((d + j : Nat) : Int) = b2 + (j : Int) := by omega
      rw [this]
  have hgenR : ∀ (c1 c2 : Int), c1 ≤ c2 →
      (∀ t, t < c2 → g.coeff t = 0) →
      (∀ (b : Int), (∀ t, t < b → f.coeff t = 0) →
        (if k < b + c1 then (0 : K)
         else finSum ((k - (b + c1)).toNat + 1)
           (fun j => f.coeff (b + (j : Int)) * g.coeff (k - (b + (j : Int))))) =
        (if k < b + c2 then 0
         else finSum ((k - (b + c2)).toNat + 1)
           (fun j => f.coeff (b + (j : Int)) * g.coeff (k - (b + (j : Int)))))) := by
    intro c1 c2 hle hc2 b hb
    by_cases hk2 : k < b + c2
    · rw [if_pos hk2]
      by_cases hk1 : k < b + c1
      · rw [if_pos hk1]
      · rw [if_neg hk1]
        apply finSum_eq_zero
        intro j hj
        have : k - (b + (j : Int)) < c2 := by omega
        rw [hc2 _ this, mul_zero]
    · have hk1 : ¬ k < b + c1 := by omega
      rw [if_neg hk1, if_neg hk2]
      have hsplit : (k - (b + c1)).toNat + 1 = ((k - (b + c2)).toNat + 1) + (c2 - c1).toNat := by omega
      rw [hsplit, finSum_shift]
      have hz : finSum (c2 - c1).toNat
          (fun j => f.coeff (b + (((k - (b + c2)).toNat + 1 + j : Nat) : Int)) *
            g.coeff (k - (b + (((k - (b + c2)).toNat + 1 + j : Nat) : Int)))) = 0 := by
        apply finSum_eq_zero
        intro j _
        have : k - (b + (((k - (b + c2)).toNat + 1 + j : Nat) : Int)) < c2 := by omega
        rw [hc2 _ this, mul_zero]
      rw [hz, add_zero]
  let B := min f.bound bf
  let C := min g.bound bg
  dsimp only [laurentMul]
  have h1 := hgen B f.bound (Int.min_le_left _ _) f.zero_lt g.bound g.zero_lt
  have h2 := hgenR C g.bound (Int.min_le_left _ _) g.zero_lt B (fun t ht => f.zero_lt t (Int.lt_of_lt_of_le ht (Int.min_le_left _ _)))
  have h3 := hgen B bf (Int.min_le_right _ _) hbf bg hbg
  have h4 := hgenR C bg (Int.min_le_right _ _) hbg B (fun t ht => hbf t (Int.lt_of_lt_of_le ht (Int.min_le_right _ _)))
  rw [← h1, ← h2, h4, h3]

private lemma laurentMul_congr {K : Type} [Field K] {f₁ f₂ g₁ g₂ : LaurentSeries K}
    (hf : laurentEq f₁ f₂) (hg : laurentEq g₁ g₂) :
    laurentEq (laurentMul f₁ g₁) (laurentMul f₂ g₂) := by
  intro k
  rw [laurentMul_coeff_eq f₁ g₁ f₂.bound g₂.bound
    (fun t ht => by rw [hf t]; exact f₂.zero_lt t ht)
    (fun t ht => by rw [hg t]; exact g₂.zero_lt t ht)]
  dsimp only [laurentMul]
  split
  · rfl
  · apply finSum_congr
    intro j _; rw [hf, hg]

private lemma laurentMul_laurentT {K : Type} [Field K] (a b : Int) :
    laurentEq (laurentMul (laurentT (K := K) a) (laurentT (K := K) b)) (laurentT (a + b)) := by
  intro k
  dsimp only [laurentMul, laurentT]
  by_cases hlt : k < a + b
  · rw [if_pos hlt, if_neg (Int.ne_of_lt hlt)]
  · rw [if_neg hlt]
    by_cases heq : k = a + b
    · subst heq
      have h0 : (a + b - (a + b)).toNat = 0 := by omega
      have hab : a + b - a = b := by omega
      rw [h0, if_pos rfl]
      simp [finSum, hab]
    · rw [if_neg heq]
      apply finSum_eq_zero
      intro j _
      by_cases hj : j = 0
      · subst hj
        have hne : k - a ≠ b := by omega
        simp [hne]
      · have hne : a + (j : Int) ≠ a := by omega
        simp [hne]

private lemma laurentScale_laurentT {K : Type} [Field K] (m : Nat) (hm : 0 < m) (a : Int) :
    laurentEq (laurentScale m hm (laurentT (K := K) a)) (laurentT ((m : Int) * a)) := by
  intro k
  dsimp only [laurentScale, laurentT]
  by_cases hmod : k % (m : Int) = 0
  · rw [if_pos hmod]
    have hdiv : (m : Int) * (k / (m : Int)) = k := by
      have := Int.mul_ediv_add_emod k (m : Int)
      omega
    by_cases heq : k / (m : Int) = a
    · rw [if_pos heq, if_pos (by rw [← heq, hdiv])]
    · rw [if_neg heq, if_neg (fun hk => heq (by
        have h1 : (m : Int) * (k / (m : Int)) = (m : Int) * a := hdiv.trans hk
        have hm0 : (m : Int) ≠ 0 := by omega
        exact Int.eq_of_mul_eq_mul_left hm0 h1))]
  · rw [if_neg hmod, if_neg]
    intro hk
    apply hmod
    rw [hk, Int.mul_emod_right]

end LaurentHelpers

-- ============================================================================
-- Section 2: Part 1 — Laurent Inversion, Scale Hom, Puiseux Radical Tower
-- ============================================================================

section Part1

private def finSumSub {K : Type} [Field K] : (N : Nat) → (∀ j, j < N → K) → K
  | 0, _ => 0
  | n + 1, F => finSumSub n (fun j hj => F j (Nat.lt_succ_of_lt hj)) + F n (Nat.lt_succ_self n)

private lemma finSumSub_eq {K : Type} [Field K] (N : Nat) (F : Nat → K) :
    finSumSub N (fun j _ => F j) = finSum N F := by
  induction N with
  | zero => rfl
  | succ n ih => simp [finSumSub, finSum, ih]

private def invCoeffAux {K : Type} [Field K] (f : LaurentSeries K) (v : Int) : Nat → K
  | 0 => (f.coeff v)⁻¹
  | n + 1 =>
    -(f.coeff v)⁻¹ *
      finSumSub (n + 1) (fun j _ => f.coeff (v + ((n + 1 - j : Nat) : Int)) * invCoeffAux f v j)

private lemma exists_least_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k < n, ¬ P k := by
  rcases h with ⟨N, hN⟩
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hlt : ∃ k, k < N ∧ P k
    · rcases hlt with ⟨k, hk, hPk⟩; exact ih k hk hPk
    · exact ⟨N, hN, fun k hk hPk => hlt ⟨k, hk, hPk⟩⟩

private lemma laurent_inv_exists {K : Type} [Field K] [DecidableEq K]
    (f : LaurentSeries K) (hnev : ∃ k : Int, f.coeff k ≠ 0) :
    ∃ g : LaurentSeries K,
      laurentEq (laurentMul f g) (laurentOne K) ∧
      laurentEq (laurentMul g f) (laurentOne K) := by
  have hex : ∃ n : Nat, f.coeff (f.bound + (n : Int)) ≠ 0 := by
    rcases hnev with ⟨k, hk⟩
    have hge : f.bound ≤ k := by
      by_contra hlt
      exact hk (f.zero_lt k (Int.not_le.mp hlt))
    refine ⟨(k - f.bound).toNat, ?_⟩
    have : f.bound + ((k - f.bound).toNat : Int) = k := by omega
    rw [this]; exact hk
  obtain ⟨n₀, hn₀, hn₀_min⟩ := exists_least_nat hex
  let v : Int := f.bound + (n₀ : Int)
  have hv_lt : ∀ k : Int, k < v → f.coeff k = 0 := by
    intro k hk
    by_cases hkb : k < f.bound
    · exact f.zero_lt k hkb
    · have hlt : (k - f.bound).toNat < n₀ := by omega
      have h0 := hn₀_min _ hlt
      have heq : f.bound + ((k - f.bound).toNat : Int) = k := by omega
      rw [heq] at h0
      exact Classical.byContradiction h0
  let g : LaurentSeries K := {
    coeff := fun k => if k < -v then 0 else invCoeffAux f v (k - (-v)).toNat
    bound := -v
    zero_lt := fun k hk => by simp [hk]
  }
  have hmul : laurentEq (laurentMul f g) (laurentOne K) := by
    intro k
    rw [laurentMul_coeff_eq f g v (-v) hv_lt g.zero_lt k]
    dsimp only [laurentOne]
    have hv0 : v + -v = 0 := by omega
    rw [hv0]
    by_cases hk : k < 0
    · rw [if_pos hk, if_neg (Int.ne_of_lt hk)]
    · rw [if_neg hk]
      have hk0 : 0 ≤ k := Int.not_lt.mp hk
      cases hm : k.toNat with
      | zero =>
        have hk_eq : k = 0 := by omega
        subst hk_eq
        simp only [Int.sub_zero, Int.toNat_zero, finSum, zero_add, Int.ofNat_zero, Int.add_zero,
          Int.zero_sub, ite_true]
        dsimp only [g]
        rw [if_neg (Int.not_lt.mpr (Int.le_refl _))]
        have hsub : (-v - -v).toNat = 0 := by omega
        rw [hsub]
        rw [invCoeffAux]
        exact mul_inv_cancel₀ hn₀
      | succ m =>
        have hk_ne : k ≠ 0 := by omega
        rw [if_neg hk_ne]
        have hN : (k - 0).toNat = m + 1 := by omega
        rw [hN]
        -- Reverse the sum so j indexes g
        rw [finSum_rev]
        have hterm : ∀ j, j < m + 2 →
            f.coeff (v + ((m + 2 - 1 - j : Nat) : Int)) *
              g.coeff (k - (v + ((m + 2 - 1 - j : Nat) : Int))) =
            f.coeff (v + ((m + 1 - j : Nat) : Int)) * invCoeffAux f v j := by
          intro j hj
          have h1 : m + 2 - 1 - j = m + 1 - j := by omega
          rw [h1]
          dsimp only [g]
          have hge : ¬ k - (v + ((m + 1 - j : Nat) : Int)) < -v := by omega
          rw [if_neg hge]
          have hto : (k - (v + ((m + 1 - j : Nat) : Int)) - -v).toNat = j := by omega
          rw [hto]
        rw [finSum_congr hterm]
        rw [finSum]
        have hlast : m + 1 - (m + 1) = 0 := by omega
        rw [hlast, Int.ofNat_zero, Int.add_zero]
        have hrec : invCoeffAux f v (m + 1) =
            -(f.coeff v)⁻¹ *
              finSum (m + 1) (fun j => f.coeff (v + ((m + 1 - j : Nat) : Int)) * invCoeffAux f v j) := by
          rw [invCoeffAux, finSumSub_eq]
        rw [hrec, ← mul_assoc, mul_neg, mul_inv_cancel₀ hn₀, neg_mul, one_mul, add_neg_cancel]
  exact ⟨g, hmul, fun k => (laurentMul_comm g f k).trans (hmul k)⟩

private lemma laurentScale_inj {K : Type} [Field K] (n : Nat) (hn : 0 < n)
    (f g : LaurentSeries K) (h : laurentEq (laurentScale n hn f) (laurentScale n hn g)) :
    laurentEq f g := by
  intro k
  have hk := h ((n : Int) * k)
  dsimp only [laurentScale] at hk
  rw [Int.mul_emod_right, if_pos rfl, if_pos rfl,
    Int.mul_ediv_cancel_left k (by omega : (n : Int) ≠ 0)] at hk
  exact hk

private lemma laurentScale_add {K : Type} [Field K] (n : Nat) (hn : 0 < n)
    (f g : LaurentSeries K) :
    laurentEq (laurentScale n hn (laurentAdd f g))
      (laurentAdd (laurentScale n hn f) (laurentScale n hn g)) := by
  intro k
  dsimp only [laurentScale, laurentAdd]
  split
  · rfl
  · simp

private lemma laurentScale_mul {K : Type} [Field K] (n : Nat) (hn : 0 < n)
    (f g : LaurentSeries K) :
    laurentEq (laurentScale n hn (laurentMul f g))
      (laurentMul (laurentScale n hn f) (laurentScale n hn g)) := by
  intro k
  dsimp only [laurentScale, laurentMul]
  by_cases hmod : k % (n : Int) = 0
  · rw [if_pos hmod]
    let m : Int := k / (n : Int)
    have hkm : k = (n : Int) * m := by
      have h := Int.mul_ediv_add_emod k (n : Int)
      rw [hmod, Int.add_zero] at h
      exact h.symm
    have hlt_iff : m < f.bound + g.bound ↔ k < (n : Int) * f.bound + (n : Int) * g.bound := by
      rw [hkm, ← Int.mul_add]
      constructor
      · intro h; exact Int.mul_lt_mul_of_pos_left h (Int.ofNat_lt.mpr hn)
      · intro h
        by_contra hge
        have hle := Int.mul_le_mul_of_nonneg_left (Int.not_lt.mp hge) (Int.le_of_lt (Int.ofNat_lt.mpr hn))
        exact Int.not_le.mpr h hle
    by_cases hm : m < f.bound + g.bound
    · rw [if_pos hm, if_pos (hlt_iff.mp hm)]
    · rw [if_neg hm, if_neg (fun h => hm (hlt_iff.mpr h))]
      let M : Nat := (m - (f.bound + g.bound)).toNat
      have hNM : (k - ((n : Int) * f.bound + (n : Int) * g.bound)).toNat = n * M := by
        have h1 : k - ((n : Int) * f.bound + (n : Int) * g.bound) = (n : Int) * (m - (f.bound + g.bound)) := by
          rw [hkm, ← Int.mul_add, ← Int.mul_sub]
        rw [h1]
        have hge : 0 ≤ m - (f.bound + g.bound) := by omega
        have h2 : (m - (f.bound + g.bound)) = (M : Int) := by omega
        rw [h2, ← Int.natCast_mul, Int.toNat_natCast]
      rw [hNM]
      -- Prove by induction on M that summing over j < n * M + 1 picks out multiples of n
      have hsum : ∀ (t : Nat),
          finSum (t + 1) (fun j => f.coeff (f.bound + (j : Int)) * g.coeff (m - (f.bound + (j : Int)))) =
          finSum (n * t + 1) (fun j =>
            (if ((n : Int) * f.bound + (j : Int)) % (n : Int) = 0 then
              f.coeff (((n : Int) * f.bound + (j : Int)) / (n : Int)) else 0) *
            (if (k - ((n : Int) * f.bound + (j : Int))) % (n : Int) = 0 then
              g.coeff ((k - ((n : Int) * f.bound + (j : Int))) / (n : Int)) else 0)) := by
        intro t
        induction t with
        | zero =>
          simp only [Nat.mul_zero, finSum, zero_add, Int.ofNat_zero, Int.add_zero]
          have h1 : ((n : Int) * f.bound) % (n : Int) = 0 := Int.mul_emod_right _ _
          have h2 : (k - (n : Int) * f.bound) % (n : Int) = 0 := by
            rw [hkm, ← Int.mul_sub]; exact Int.mul_emod_right _ _
          rw [if_pos h1, if_pos h2,
            Int.mul_ediv_cancel_left _ (by omega : (n : Int) ≠ 0)]
          have h3 : (k - (n : Int) * f.bound) / (n : Int) = m - f.bound := by
            rw [hkm, ← Int.mul_sub, Int.mul_ediv_cancel_left _ (by omega : (n : Int) ≠ 0)]
          rw [h3]
        | succ t ih =>
          rw [finSum, ih]
          have hlen : n * (t + 1) + 1 = (n * t + 1) + n := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [hlen, finSum_shift (n * t + 1) n]
          congr 1
          have hlast_idx : n - 1 < n := by omega
          rw [finSum_single hlast_idx]
          · have hidx : (n * t + 1 + (n - 1) : Nat) = n * (t + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            rw [hidx]
            have h1 : ((n : Int) * f.bound + ((n * (t + 1) : Nat) : Int)) = (n : Int) * (f.bound + ((t + 1 : Nat) : Int)) := by
              rw [Int.natCast_mul, Int.mul_add]
            have h2 : k - (n : Int) * (f.bound + ((t + 1 : Nat) : Int)) =
                (n : Int) * (m - (f.bound + ((t + 1 : Nat) : Int))) := by
              rw [hkm, ← Int.mul_sub]
            rw [h1, h2, Int.mul_emod_right, Int.mul_emod_right, if_pos rfl, if_pos rfl,
              Int.mul_ediv_cancel_left _ (by omega : (n : Int) ≠ 0),
              Int.mul_ediv_cancel_left _ (by omega : (n : Int) ≠ 0)]
          · intro j hj hne
            have hnotdiv : ¬ ((n : Int) * f.bound + ((n * t + 1 + j : Nat) : Int)) % (n : Int) = 0 := by
              have h1 : (n : Int) * f.bound + ((n * t + 1 + j : Nat) : Int) =
                  (n : Int) * (f.bound + (t : Int)) + ((j + 1 : Nat) : Int) := by
                rw [Int.mul_add, Int.add_assoc, ← Int.natCast_mul, ← Int.natCast_add]
                congr 2; omega
              rw [h1, Int.mul_add_emod_self_left]
              have hlt1 : 0 < j + 1 := by omega
              have hlt2 : j + 1 < n := by omega
              have : ((j + 1 : Nat) : Int) % (n : Int) = ((j + 1 : Nat) : Int) :=
                Int.emod_eq_of_lt (by omega) (by omega)
              rw [this]; omega
            rw [if_neg hnotdiv, zero_mul]
      exact hsum M
  · rw [if_neg hmod]
    split
    · rfl
    · symm
      apply finSum_eq_zero
      intro j _
      by_cases h1 : ((n : Int) * f.bound + (j : Int)) % (n : Int) = 0
      · have h2 : ¬ (k - ((n : Int) * f.bound + (j : Int))) % (n : Int) = 0 := by
          intro h2
          apply hmod
          have hsum : (k - ((n : Int) * f.bound + (j : Int))) + ((n : Int) * f.bound + (j : Int)) = k := by omega
          rw [← hsum, Int.add_emod, h1, h2]; simp
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

private lemma laurentScale_comp {K : Type} [Field K] (a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (f : LaurentSeries K) :
    laurentEq (laurentScale a ha (laurentScale b hb f)) (laurentScale (a * b) (Nat.mul_pos ha hb) f) := by
  intro k
  dsimp only [laurentScale]
  by_cases h1 : k % (a : Int) = 0
  · rw [if_pos h1]
    by_cases h2 : (k / (a : Int)) % (b : Int) = 0
    · rw [if_pos h2]
      have hdiv1 : (a : Int) * (k / (a : Int)) = k := by
        have := Int.mul_ediv_add_emod k (a : Int); omega
      have hdiv2 : (b : Int) * ((k / (a : Int)) / (b : Int)) = k / (a : Int) := by
        have := Int.mul_ediv_add_emod (k / (a : Int)) (b : Int); omega
      have hmul : ((a * b : Nat) : Int) * ((k / (a : Int)) / (b : Int)) = k := by
        rw [Int.natCast_mul, Int.mul_assoc, hdiv2, hdiv1]
      have hmodab : k % ((a * b : Nat) : Int) = 0 := by
        rw [← hmul, Int.mul_emod_right]
      rw [if_pos hmodab]
      have hdivab : k / ((a * b : Nat) : Int) = (k / (a : Int)) / (b : Int) := by
        calc k / ((a * b : Nat) : Int)
            = ((a * b : Nat) : Int) * ((k / (a : Int)) / (b : Int)) / ((a * b : Nat) : Int) :=
              congrArg (· / ((a * b : Nat) : Int)) hmul.symm
          _ = (k / (a : Int)) / (b : Int) :=
              Int.mul_ediv_cancel_left _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos ha hb)))
      rw [hdivab]
    · rw [if_neg h2]
      have hnot : ¬ k % ((a * b : Nat) : Int) = 0 := by
        intro hab
        apply h2
        have hdiv : ((a * b : Nat) : Int) * (k / ((a * b : Nat) : Int)) = k := by
          have := Int.mul_ediv_add_emod k ((a * b : Nat) : Int); omega
        have hkdiv : k / (a : Int) = (b : Int) * (k / ((a * b : Nat) : Int)) := by
          have hk' : (a : Int) * ((b : Int) * (k / ((a * b : Nat) : Int))) = k := by
            rw [← Int.mul_assoc, ← Int.natCast_mul]; exact hdiv
          calc k / (a : Int)
              = (a : Int) * ((b : Int) * (k / ((a * b : Nat) : Int))) / (a : Int) :=
                congrArg (· / (a : Int)) hk'.symm
            _ = (b : Int) * (k / ((a * b : Nat) : Int)) :=
                Int.mul_ediv_cancel_left _ (by omega : (a : Int) ≠ 0)
        rw [hkdiv, Int.mul_emod_right]
      rw [if_neg hnot]
  · rw [if_neg h1]
    have hnot : ¬ k % ((a * b : Nat) : Int) = 0 := by
      intro hab
      apply h1
      have hdiv : ((a * b : Nat) : Int) * (k / ((a * b : Nat) : Int)) = k := by
        have := Int.mul_ediv_add_emod k ((a * b : Nat) : Int); omega
      have : (a : Int) * ((b : Int) * (k / ((a * b : Nat) : Int))) = k := by
        rw [← Int.mul_assoc, ← Int.natCast_mul]; exact hdiv
      rw [← this, Int.mul_emod_right]
    rw [if_neg hnot]

private lemma laurentScale_congr {K : Type} [Field K] (m : Nat) (hm : 0 < m)
    {f g : LaurentSeries K} (h : laurentEq f g) :
    laurentEq (laurentScale m hm f) (laurentScale m hm g) := by
  intro k
  dsimp only [laurentScale]
  split
  · exact h _
  · rfl

private lemma puiseuxRel_trans {K : Type} [Field K] {p q r : PuiseuxRep K}
    (hpq : PuiseuxRel K p q) (hqr : PuiseuxRel K q r) : PuiseuxRel K p r := by
  apply laurentScale_inj q.deg q.deg_pos
  intro k
  have h1 := laurentScale_comp q.deg r.deg q.deg_pos r.deg_pos p.series k
  have h2 := laurentScale_comp r.deg q.deg r.deg_pos q.deg_pos p.series k
  have h3 := laurentScale_congr r.deg r.deg_pos hpq k
  have h4 := laurentScale_comp r.deg p.deg r.deg_pos p.deg_pos q.series k
  have h5 := laurentScale_comp p.deg r.deg p.deg_pos r.deg_pos q.series k
  have h6 := laurentScale_congr p.deg p.deg_pos hqr k
  have h7 := laurentScale_comp p.deg q.deg p.deg_pos q.deg_pos r.series k
  have h8 := laurentScale_comp q.deg p.deg q.deg_pos p.deg_pos r.series k
  have hcomm1 : laurentEq (laurentScale (q.deg * r.deg) (Nat.mul_pos q.deg_pos r.deg_pos) p.series)
      (laurentScale (r.deg * q.deg) (Nat.mul_pos r.deg_pos q.deg_pos) p.series) := by
    intro t; simp only [laurentScale, Nat.mul_comm q.deg r.deg]
  have hcomm2 : laurentEq (laurentScale (r.deg * p.deg) (Nat.mul_pos r.deg_pos p.deg_pos) q.series)
      (laurentScale (p.deg * r.deg) (Nat.mul_pos p.deg_pos r.deg_pos) q.series) := by
    intro t; simp only [laurentScale, Nat.mul_comm r.deg p.deg]
  have hcomm3 : laurentEq (laurentScale (p.deg * q.deg) (Nat.mul_pos p.deg_pos q.deg_pos) r.series)
      (laurentScale (q.deg * p.deg) (Nat.mul_pos q.deg_pos p.deg_pos) r.series) := by
    intro t; simp only [laurentScale, Nat.mul_comm p.deg q.deg]
  calc (laurentScale q.deg q.deg_pos (laurentScale r.deg r.deg_pos p.series)).coeff k
      = (laurentScale (q.deg * r.deg) (Nat.mul_pos q.deg_pos r.deg_pos) p.series).coeff k := h1
    _ = (laurentScale (r.deg * q.deg) (Nat.mul_pos r.deg_pos q.deg_pos) p.series).coeff k := hcomm1 k
    _ = (laurentScale r.deg r.deg_pos (laurentScale q.deg q.deg_pos p.series)).coeff k := h2.symm
    _ = (laurentScale r.deg r.deg_pos (laurentScale p.deg p.deg_pos q.series)).coeff k := h3
    _ = (laurentScale (r.deg * p.deg) (Nat.mul_pos r.deg_pos p.deg_pos) q.series).coeff k := h4
    _ = (laurentScale (p.deg * r.deg) (Nat.mul_pos p.deg_pos r.deg_pos) q.series).coeff k := hcomm2 k
    _ = (laurentScale p.deg p.deg_pos (laurentScale r.deg r.deg_pos q.series)).coeff k := h5.symm
    _ = (laurentScale p.deg p.deg_pos (laurentScale q.deg q.deg_pos r.series)).coeff k := h6
    _ = (laurentScale (p.deg * q.deg) (Nat.mul_pos p.deg_pos q.deg_pos) r.series).coeff k := h7
    _ = (laurentScale (q.deg * p.deg) (Nat.mul_pos q.deg_pos p.deg_pos) r.series).coeff k := hcomm3 k
    _ = (laurentScale q.deg q.deg_pos (laurentScale p.deg p.deg_pos r.series)).coeff k := h8.symm

private lemma puiseuxPow_root_rel {K : Type} [Field K] (n : Nat) (hn : 0 < n) (k : Nat) :
    PuiseuxRel K (puiseuxPow (puiseuxRoot K n hn) k) ⟨n, hn, laurentT (k : Int)⟩ := by
  induction k with
  | zero =>
    intro t
    dsimp only [puiseuxPow, puiseuxOne, laurentScale, laurentOne, laurentT]
    by_cases hmod : t % (n : Int) = 0
    · rw [if_pos hmod, Int.ofNat_one, Int.emod_one, if_pos rfl, Int.ediv_one, Int.ofNat_zero]
      have hdiv : (n : Int) * (t / (n : Int)) = t := by
        have := Int.mul_ediv_add_emod t (n : Int); omega
      by_cases ht : t = 0
      · subst ht; simp
      · have hne : t / (n : Int) ≠ 0 := by intro h0; rw [h0, Int.mul_zero] at hdiv; exact ht hdiv.symm
        rw [if_neg hne, if_neg ht]
    · rw [if_neg hmod, Int.ofNat_one, Int.emod_one, if_pos rfl, Int.ediv_one, Int.ofNat_zero]
      have hne : t ≠ 0 := by intro h0; subst h0; simp at hmod
      rw [if_neg hne]
  | succ k ih =>
    intro t
    have h1 := laurentScale_mul n hn
      (laurentScale n hn (puiseuxPow (puiseuxRoot K n hn) k).series)
      (laurentScale (puiseuxPow (puiseuxRoot K n hn) k).deg
        (puiseuxPow (puiseuxRoot K n hn) k).deg_pos (laurentT (K := K) 1)) t
    have hleft : laurentEq
        (laurentScale n hn (laurentScale n hn (puiseuxPow (puiseuxRoot K n hn) k).series))
        (laurentT ((n : Int) * ((puiseuxPow (puiseuxRoot K n hn) k).deg : Int) * (k : Int))) := by
      intro s
      have hs1 := laurentScale_congr n hn ih s
      have hs2 := laurentScale_comp n (puiseuxPow (puiseuxRoot K n hn) k).deg hn
        (puiseuxPow (puiseuxRoot K n hn) k).deg_pos (laurentT (K := K) (k : Int)) s
      have hs3 := laurentScale_laurentT (K := K) (n * (puiseuxPow (puiseuxRoot K n hn) k).deg)
        (Nat.mul_pos hn (puiseuxPow (puiseuxRoot K n hn) k).deg_pos) (k : Int) s
      rw [hs1, hs2, hs3, Int.natCast_mul]
    have hright : laurentEq
        (laurentScale n hn (laurentScale (puiseuxPow (puiseuxRoot K n hn) k).deg
          (puiseuxPow (puiseuxRoot K n hn) k).deg_pos (laurentT (K := K) 1)))
        (laurentT ((n : Int) * ((puiseuxPow (puiseuxRoot K n hn) k).deg : Int))) := by
      intro s
      have hs1 := laurentScale_comp n (puiseuxPow (puiseuxRoot K n hn) k).deg hn
        (puiseuxPow (puiseuxRoot K n hn) k).deg_pos (laurentT (K := K) 1) s
      have hs2 := laurentScale_laurentT (K := K) (n * (puiseuxPow (puiseuxRoot K n hn) k).deg)
        (Nat.mul_pos hn (puiseuxPow (puiseuxRoot K n hn) k).deg_pos) 1 s
      rw [hs1, hs2, Int.natCast_mul, Int.mul_one]
    have hmul := laurentMul_congr hleft hright t
    have hmulT := laurentMul_laurentT (K := K)
      ((n : Int) * ((puiseuxPow (puiseuxRoot K n hn) k).deg : Int) * (k : Int))
      ((n : Int) * ((puiseuxPow (puiseuxRoot K n hn) k).deg : Int)) t
    have hrhs := laurentScale_laurentT (K := K) ((puiseuxPow (puiseuxRoot K n hn) k).deg * n)
      (Nat.mul_pos (puiseuxPow (puiseuxRoot K n hn) k).deg_pos hn) ((k + 1 : Nat) : Int) t
    have hexp : (n : Int) * ((puiseuxPow (puiseuxRoot K n hn) k).deg : Int) * (k : Int) +
        (n : Int) * ((puiseuxPow (puiseuxRoot K n hn) k).deg : Int) =
        (((puiseuxPow (puiseuxRoot K n hn) k).deg * n : Nat) : Int) * ((k + 1 : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_add, Int.ofNat_one, Int.mul_add, Int.mul_one,
        Int.mul_comm (n : Int)]
    calc (laurentScale n hn (puiseuxPow (puiseuxRoot K n hn) (k + 1)).series).coeff t
        = (laurentMul (laurentScale n hn (laurentScale n hn (puiseuxPow (puiseuxRoot K n hn) k).series))
            (laurentScale n hn (laurentScale (puiseuxPow (puiseuxRoot K n hn) k).deg
              (puiseuxPow (puiseuxRoot K n hn) k).deg_pos (laurentT (K := K) 1)))).coeff t := h1
      _ = (laurentMul (laurentT (K := K) ((n : Int) * ((puiseuxPow (puiseuxRoot K n hn) k).deg : Int) * (k : Int)))
            (laurentT (K := K) ((n : Int) * ((puiseuxPow (puiseuxRoot K n hn) k).deg : Int)))).coeff t := hmul
      _ = (laurentT (K := K) ((n : Int) * ((puiseuxPow (puiseuxRoot K n hn) k).deg : Int) * (k : Int) +
            (n : Int) * ((puiseuxPow (puiseuxRoot K n hn) k).deg : Int))).coeff t := hmulT
      _ = (laurentT (K := K) ((((puiseuxPow (puiseuxRoot K n hn) k).deg * n : Nat) : Int) * ((k + 1 : Nat) : Int))).coeff t := by
            rw [hexp]
      _ = (laurentScale (puiseuxPow (puiseuxRoot K n hn) (k + 1)).deg
            (puiseuxPow (puiseuxRoot K n hn) (k + 1)).deg_pos (laurentT (K := K) ((k + 1 : Nat) : Int))).coeff t := hrhs.symm

private lemma puiseuxRoot_pow_eq_X {K : Type} [Field K] (n : Nat) (hn : 0 < n) :
    PuiseuxRel K (puiseuxPow (puiseuxRoot K n hn) n) (puiseuxX K) := by
  refine puiseuxRel_trans (puiseuxPow_root_rel n hn n) ?_
  intro t
  dsimp only [puiseuxX]
  have h1 := laurentScale_laurentT (K := K) 1 Nat.zero_lt_one (n : Int) t
  have h2 := laurentScale_laurentT (K := K) n hn 1 t
  rw [h1, h2]
  simp

private lemma laurentScale_eq_of_eq {K : Type} [Field K] {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : a = b) (f : LaurentSeries K) :
    laurentEq (laurentScale a ha f) (laurentScale b hb f) := by
  subst h; intro _; rfl

private lemma evalPoly_zeros {K : Type} [Field K] (k : Nat) (p : PuiseuxRep K) :
    PuiseuxRel K (evalPolyOverKX (List.replicate k ([] : List K) ++ [[(1 : K)]]) p)
      (puiseuxPow p k) := by
  induction k with
  | zero =>
    intro t
    dsimp only [List.replicate, List.nil_append, evalPolyOverKX, puiseuxPow, puiseuxAdd,
      puiseuxMul, puiseuxZero, puiseuxOne, polyToLaurent, laurentAdd, laurentMul, laurentScale,
      laurentZero, laurentOne]
    simp only [Int.ofNat_one, Int.emod_one, Int.ediv_one, Nat.one_mul, Nat.mul_one,
      mul_zero, finSum_zero, ite_true, ite_self, add_zero]
    by_cases hmod : t % (p.deg : Int) = 0
    · rw [if_pos hmod, if_pos hmod]
      by_cases h0 : t / (p.deg : Int) = 0
      · rw [h0]; simp
      · rw [if_neg h0]
        by_cases hlt : t / (p.deg : Int) < 0
        · rw [if_pos hlt]
        · rw [if_neg hlt]
          cases hm : (t / (p.deg : Int)).toNat with
          | zero => exfalso; apply h0; omega
          | succ m => rfl
    · rw [if_neg hmod, if_neg hmod]
  | succ k ih =>
    have hadd0 : ∀ q : PuiseuxRep K,
        PuiseuxRel K (puiseuxAdd ⟨1, Nat.zero_lt_one, polyToLaurent ([] : List K)⟩ q) q := by
      intro q t
      dsimp only [puiseuxAdd, laurentAdd, laurentScale, polyToLaurent]
      have h0 : ∀ s : Int, (if s < 0 then (0 : K) else match ([] : List K)[s.toNat]? with | some c => c | none => 0) = 0 := by
        intro s; split <;> rfl
      simp only [Nat.one_mul, Int.ofNat_one, Int.emod_one, Int.ediv_one, ite_true]
      by_cases hmod : t % (q.deg : Int) = 0
      · rw [if_pos hmod, if_pos hmod]
        split
        · split <;> exact zero_add _
        · rw [zero_add]
      · rw [if_neg hmod, if_neg hmod]
    have hmul_congr : ∀ {a b : PuiseuxRep K}, PuiseuxRel K a b →
        PuiseuxRel K (puiseuxMul p a) (puiseuxMul b p) := by
      intro a b hab t
      dsimp only [puiseuxMul]
      have h1 := laurentScale_mul (b.deg * p.deg) (Nat.mul_pos b.deg_pos p.deg_pos)
        (laurentScale a.deg a.deg_pos p.series) (laurentScale p.deg p.deg_pos a.series) t
      have h2 := laurentScale_mul (p.deg * a.deg) (Nat.mul_pos p.deg_pos a.deg_pos)
        (laurentScale p.deg p.deg_pos b.series) (laurentScale b.deg b.deg_pos p.series) t
      rw [h2, h1]
      have hleft : laurentEq
          (laurentScale (b.deg * p.deg) (Nat.mul_pos b.deg_pos p.deg_pos) (laurentScale a.deg a.deg_pos p.series))
          (laurentScale (p.deg * a.deg) (Nat.mul_pos p.deg_pos a.deg_pos) (laurentScale b.deg b.deg_pos p.series)) := by
        intro s
        rw [laurentScale_comp, laurentScale_comp]
        exact laurentScale_eq_of_eq _ _ (by rw [Nat.mul_comm b.deg p.deg, Nat.mul_assoc, Nat.mul_comm b.deg a.deg, ← Nat.mul_assoc]) p.series s
      have hright : laurentEq
          (laurentScale (b.deg * p.deg) (Nat.mul_pos b.deg_pos p.deg_pos) (laurentScale p.deg p.deg_pos a.series))
          (laurentScale (p.deg * a.deg) (Nat.mul_pos p.deg_pos a.deg_pos) (laurentScale p.deg p.deg_pos b.series)) := by
        intro s
        rw [laurentScale_comp, laurentScale_comp]
        have hcomp1 := laurentScale_comp (p.deg * p.deg) b.deg (Nat.mul_pos p.deg_pos p.deg_pos) b.deg_pos a.series s
        have hcomp2 := laurentScale_comp (p.deg * p.deg) a.deg (Nat.mul_pos p.deg_pos p.deg_pos) a.deg_pos b.series s
        have hs1 := laurentScale_eq_of_eq (Nat.mul_pos (Nat.mul_pos b.deg_pos p.deg_pos) p.deg_pos)
          (Nat.mul_pos (Nat.mul_pos p.deg_pos p.deg_pos) b.deg_pos)
          (by rw [Nat.mul_assoc, Nat.mul_comm b.deg (p.deg * p.deg)]) a.series s
        have hs2 := laurentScale_eq_of_eq (Nat.mul_pos (Nat.mul_pos p.deg_pos a.deg_pos) p.deg_pos)
          (Nat.mul_pos (Nat.mul_pos p.deg_pos p.deg_pos) a.deg_pos)
          (by rw [Nat.mul_comm p.deg a.deg, Nat.mul_assoc, Nat.mul_comm a.deg (p.deg * p.deg)]) b.series s
        rw [hs1, ← hcomp1, laurentScale_congr (p.deg * p.deg) (Nat.mul_pos p.deg_pos p.deg_pos) hab s, hcomp2, ← hs2]
      rw [laurentMul_congr hleft hright t, laurentMul_comm]
    refine puiseuxRel_trans (hadd0 _) (hmul_congr ih)

private lemma puiseuxRoot_isAlg {K : Type} [Field K] (n : Nat) (hn : 0 < n) :
    IsAlgOverRat K (puiseuxRoot K n hn) := by
  let P : List (List K) := [(0 : K), -1] :: (List.replicate (n - 1) [] ++ [[(1 : K)]])
  refine ⟨P, ?_, ?_⟩
  · refine ⟨[(1 : K)], ?_, 1, List.mem_cons_self, field_one_ne_zero⟩
    exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  · -- evalPolyOverKX P root = puiseuxAdd (-X) (puiseuxMul root (evalPoly (n-1 zeros ++ [1]) root))
    -- ~ puiseuxAdd (-X) (puiseuxPow root n) ~ puiseuxAdd (-X) X ~ 0
    have hrest := evalPoly_zeros (n - 1) (puiseuxRoot K n hn)
    -- puiseuxMul root (evalPoly rest root) ~ puiseuxPow root n ~ puiseuxX K
    have hmul : PuiseuxRel K
        (puiseuxMul (puiseuxRoot K n hn)
          (evalPolyOverKX (List.replicate (n - 1) [] ++ [[(1 : K)]]) (puiseuxRoot K n hn)))
        (puiseuxX K) := by
      have h1 : PuiseuxRel K
          (puiseuxMul (puiseuxRoot K n hn)
            (evalPolyOverKX (List.replicate (n - 1) [] ++ [[(1 : K)]]) (puiseuxRoot K n hn)))
          (puiseuxPow (puiseuxRoot K n hn) ((n - 1) + 1)) := by
        intro t
        dsimp only [puiseuxPow, puiseuxMul]
        have ha := laurentScale_mul ((puiseuxPow (puiseuxRoot K n hn) (n - 1)).deg * (puiseuxRoot K n hn).deg)
          (Nat.mul_pos (puiseuxPow (puiseuxRoot K n hn) (n - 1)).deg_pos (puiseuxRoot K n hn).deg_pos)
          (laurentScale (evalPolyOverKX (List.replicate (n - 1) [] ++ [[(1 : K)]]) (puiseuxRoot K n hn)).deg
            (evalPolyOverKX (List.replicate (n - 1) [] ++ [[(1 : K)]]) (puiseuxRoot K n hn)).deg_pos
            (puiseuxRoot K n hn).series)
          (laurentScale (puiseuxRoot K n hn).deg (puiseuxRoot K n hn).deg_pos
            (evalPolyOverKX (List.replicate (n - 1) [] ++ [[(1 : K)]]) (puiseuxRoot K n hn)).series) t
        have hb := laurentScale_mul
          ((puiseuxRoot K n hn).deg * (evalPolyOverKX (List.replicate (n - 1) [] ++ [[(1 : K)]]) (puiseuxRoot K n hn)).deg)
          (Nat.mul_pos (puiseuxRoot K n hn).deg_pos
            (evalPolyOverKX (List.replicate (n - 1) [] ++ [[(1 : K)]]) (puiseuxRoot K n hn)).deg_pos)
          (laurentScale (puiseuxRoot K n hn).deg (puiseuxRoot K n hn).deg_pos
            (puiseuxPow (puiseuxRoot K n hn) (n - 1)).series)
          (laurentScale (puiseuxPow (puiseuxRoot K n hn) (n - 1)).deg
            (puiseuxPow (puiseuxRoot K n hn) (n - 1)).deg_pos (puiseuxRoot K n hn).series) t
        rw [ha, hb]
        let p := puiseuxRoot K n hn
        let a := evalPolyOverKX (List.replicate (n - 1) [] ++ [[(1 : K)]]) p
        let b := puiseuxPow p (n - 1)
        have hleft : laurentEq
            (laurentScale (b.deg * p.deg) (Nat.mul_pos b.deg_pos p.deg_pos) (laurentScale a.deg a.deg_pos p.series))
            (laurentScale (p.deg * a.deg) (Nat.mul_pos p.deg_pos a.deg_pos) (laurentScale b.deg b.deg_pos p.series)) := by
          intro s
          rw [laurentScale_comp, laurentScale_comp]
          have heq : b.deg * p.deg * a.deg = p.deg * a.deg * b.deg := by
            rw [Nat.mul_comm b.deg p.deg, Nat.mul_assoc, Nat.mul_comm b.deg a.deg, ← Nat.mul_assoc]
          simp only [laurentScale, heq]
        have hright : laurentEq
            (laurentScale (b.deg * p.deg) (Nat.mul_pos b.deg_pos p.deg_pos) (laurentScale p.deg p.deg_pos a.series))
            (laurentScale (p.deg * a.deg) (Nat.mul_pos p.deg_pos a.deg_pos) (laurentScale p.deg p.deg_pos b.series)) := by
          intro s
          rw [laurentScale_comp, laurentScale_comp]
          have hcomp1 := laurentScale_comp (p.deg * p.deg) b.deg (Nat.mul_pos p.deg_pos p.deg_pos) b.deg_pos a.series s
          have hcomp2 := laurentScale_comp (p.deg * p.deg) a.deg (Nat.mul_pos p.deg_pos p.deg_pos) a.deg_pos b.series s
          have heq1 : b.deg * p.deg * p.deg = p.deg * p.deg * b.deg := by
            rw [Nat.mul_assoc, Nat.mul_comm b.deg (p.deg * p.deg)]
          have heq2 : p.deg * a.deg * p.deg = p.deg * p.deg * a.deg := by
            rw [Nat.mul_comm p.deg a.deg, Nat.mul_assoc, Nat.mul_comm a.deg (p.deg * p.deg)]
          have hs1 : (laurentScale (b.deg * p.deg * p.deg) (Nat.mul_pos (Nat.mul_pos b.deg_pos p.deg_pos) p.deg_pos) a.series).coeff s =
              (laurentScale (p.deg * p.deg * b.deg) (Nat.mul_pos (Nat.mul_pos p.deg_pos p.deg_pos) b.deg_pos) a.series).coeff s := by
            simp only [laurentScale, heq1]
          have hs2 : (laurentScale (p.deg * a.deg * p.deg) (Nat.mul_pos (Nat.mul_pos p.deg_pos a.deg_pos) p.deg_pos) b.series).coeff s =
              (laurentScale (p.deg * p.deg * a.deg) (Nat.mul_pos (Nat.mul_pos p.deg_pos p.deg_pos) a.deg_pos) b.series).coeff s := by
            simp only [laurentScale, heq2]
          rw [hs1, ← hcomp1, laurentScale_congr (p.deg * p.deg) (Nat.mul_pos p.deg_pos p.deg_pos) hrest s, hcomp2, ← hs2]
        rw [laurentMul_congr hleft hright t, laurentMul_comm]
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      rw [hn1] at h1
      exact puiseuxRel_trans h1 (puiseuxRoot_pow_eq_X n hn)
    -- Now evalPolyOverKX P root = puiseuxAdd ⟨1, 1, polyToLaurent [0, -1]⟩ q where q ~ puiseuxX K
    intro t
    dsimp only [P, evalPolyOverKX, puiseuxAdd, puiseuxZero, laurentAdd, laurentScale, laurentZero]
    simp only [Int.ofNat_one, Int.emod_one, Int.ediv_one, Nat.one_mul, ite_true, ite_self]
    have hq := hmul t
    dsimp only [puiseuxX, laurentScale, laurentT] at hq
    simp only [Int.ofNat_one, Int.emod_one, Int.ediv_one, ite_true] at hq
    rw [hq]
    dsimp only [polyToLaurent]
    let q := puiseuxMul (puiseuxRoot K n hn)
      (evalPolyOverKX (List.replicate (n - 1) [] ++ [[(1 : K)]]) (puiseuxRoot K n hn))
    by_cases hmod : t % (q.deg : Int) = 0
    · rw [if_pos hmod, if_pos hmod]
      by_cases hdiv : t / (q.deg : Int) = 1
      · rw [hdiv]; simp
      · rw [if_neg hdiv, add_zero]
        by_cases hlt : t / (q.deg : Int) < 0
        · rw [if_pos hlt]
        · rw [if_neg hlt]
          cases hm : (t / (q.deg : Int)).toNat with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => exfalso; apply hdiv; omega
            | succ m => rfl
    · rw [if_neg hmod, if_neg hmod, add_zero]

private lemma puiseuxRoot_not_laurent {K : Type} [Field K] (n : Nat) (hn : 2 ≤ n) :
    ¬ ∃ f : LaurentSeries K,
      PuiseuxRel K (puiseuxRoot K n (Nat.lt_of_lt_of_le (by decide) hn))
        ⟨1, Nat.zero_lt_one, f⟩ := by
  rintro ⟨f, hf⟩
  have h1 := hf 1
  dsimp only [puiseuxRoot, laurentScale, laurentT] at h1
  change (1 : K) = if (1 : Int) % (n : Int) = 0 then f.coeff (1 / (n : Int)) else 0 at h1
  have hmod : (1 : Int) % (n : Int) ≠ 0 := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  rw [if_neg hmod] at h1
  exact field_one_ne_zero h1

end Part1

-- ============================================================================
-- Section 3: Part 2 — Local Kummer / Puiseux Galois Group
-- ============================================================================

section Part2

private lemma kummerAut_add {K : Type} [Field K] (ζ : K) (f g : LaurentSeries K) :
    laurentEq (kummerAut ζ (laurentAdd f g)) (laurentAdd (kummerAut ζ f) (kummerAut ζ g)) := by
  intro k; dsimp only [kummerAut, laurentAdd]; exact mul_add _ _ _

private lemma kummerAut_mul {K : Type} [Field K] (ζ : K) (hζ : ζ ≠ 0) (f g : LaurentSeries K) :
    laurentEq (kummerAut ζ (laurentMul f g)) (laurentMul (kummerAut ζ f) (kummerAut ζ g)) := by
  intro k
  dsimp only [kummerAut, laurentMul]
  split
  · exact mul_zero _
  · rw [finSum_mul_left]
    apply finSum_congr
    intro j _
    have hexp : ζ ^ k = ζ ^ (f.bound + (j : Int)) * ζ ^ (k - (f.bound + (j : Int))) := by
      rw [← field_zpow_add hζ]; congr 1; omega
    rw [hexp]
    let x := ζ ^ (f.bound + (j : Int))
    let y := ζ ^ (k - (f.bound + (j : Int)))
    let a := f.coeff (f.bound + (j : Int))
    let b := g.coeff (k - (f.bound + (j : Int)))
    calc (x * y) * (a * b)
        = x * (y * (a * b)) := mul_assoc _ _ _
      _ = x * (a * (y * b)) := by rw [← mul_assoc y a b, mul_comm y a, mul_assoc]
      _ = (x * a) * (y * b) := (mul_assoc _ _ _).symm

private lemma kummerAut_inv {K : Type} [Field K] (ζ : K) (hζ : ζ ≠ 0) (f : LaurentSeries K) :
    laurentEq (kummerAut ζ (kummerAut ζ⁻¹ f)) f ∧
    laurentEq (kummerAut ζ⁻¹ (kummerAut ζ f)) f := by
  constructor
  · intro k
    dsimp only [kummerAut]
    rw [← mul_assoc, field_inv_zpow hζ, mul_inv_cancel₀ (field_zpow_ne_zero hζ k), one_mul]
  · intro k
    dsimp only [kummerAut]
    rw [← mul_assoc, field_inv_zpow hζ, field_inv_mul_cancel (field_zpow_ne_zero hζ k), one_mul]

private lemma kummerAut_faithful {K : Type} [Field K] (n : Nat) (ζ : K)
    (hprim : IsPrimitiveRoot n ζ) (a b : Fin n) :
    laurentEq (kummerAut (ζ ^ a.val) (laurentT 1)) (kummerAut (ζ ^ b.val) (laurentT 1)) ↔
      a = b := by
  have hζ0 : ζ ≠ 0 := by
    intro h0
    cases n with
    | zero => exact absurd hprim.1 (Nat.not_lt_zero _)
    | succ m =>
      have hp := hprim.2.1
      rw [h0, pow_succ, mul_zero] at hp
      exact field_one_ne_zero hp.symm
  constructor
  · intro h
    have h1 := h 1
    dsimp only [kummerAut, laurentT] at h1
    rw [if_pos rfl, zpow_one, zpow_one, mul_one, mul_one] at h1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hlt
    · have hpow : ζ ^ (b.val - a.val) = 1 := by
        have hmul : ζ ^ a.val * ζ ^ (b.val - a.val) = ζ ^ a.val * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt), mul_one]; exact h1.symm
        exact field_mul_left_cancel (field_pow_ne_zero hζ0 a.val) hmul
      exact hprim.2.2 (b.val - a.val) (by omega) (by omega) hpow
    · have hpow : ζ ^ (a.val - b.val) = 1 := by
        have hmul : ζ ^ b.val * ζ ^ (a.val - b.val) = ζ ^ b.val * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt), mul_one]; exact h1
        exact field_mul_left_cancel (field_pow_ne_zero hζ0 b.val) hmul
      exact hprim.2.2 (a.val - b.val) (by omega) (by omega) hpow
  · rintro rfl; intro _; rfl

private lemma kummerAut_fixed {K : Type} [Field K] (n : Nat) (hn : 0 < n) (ζ : K)
    (hprim : IsPrimitiveRoot n ζ) (f : LaurentSeries K) :
    laurentEq (kummerAut ζ f) f ↔ ∃ g : LaurentSeries K, laurentEq f (laurentScale n hn g) := by
  have hζ0 : ζ ≠ 0 := by
    intro h0
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ m =>
      have hp := hprim.2.1
      rw [h0, pow_succ, mul_zero] at hp
      exact field_one_ne_zero hp.symm
  constructor
  · intro hfix
    let g : LaurentSeries K := {
      coeff := fun m => f.coeff ((n : Int) * m)
      bound := f.bound / (n : Int) - 1
      zero_lt := fun m hm => by
        apply f.zero_lt
        have hdiv := Int.mul_ediv_add_emod f.bound (n : Int)
        have hmod_nonneg : 0 ≤ f.bound % (n : Int) := Int.emod_nonneg f.bound (by omega)
        have hle : m ≤ f.bound / (n : Int) - 2 := by omega
        have hmul : (n : Int) * m ≤ (n : Int) * (f.bound / (n : Int) - 2) :=
          Int.mul_le_mul_of_nonneg_left hle (by omega)
        have hexp : (n : Int) * (f.bound / (n : Int) - 2) = (n : Int) * (f.bound / (n : Int)) - 2 * (n : Int) := by
          rw [Int.mul_sub, Int.mul_comm (n : Int) 2]
        omega
    }
    refine ⟨g, fun k => ?_⟩
    dsimp only [laurentScale, g]
    by_cases hmod : k % (n : Int) = 0
    · rw [if_pos hmod]
      have hdiv : (n : Int) * (k / (n : Int)) = k := by
        have := Int.mul_ediv_add_emod k (n : Int); omega
      rw [hdiv]
    · rw [if_neg hmod]
      by_contra hne
      have hk := hfix k
      dsimp only [kummerAut] at hk
      have hzk : ζ ^ k = 1 := field_mul_right_cancel hne (hk.trans (one_mul _).symm)
      have hdiv : k = (n : Int) * (k / (n : Int)) + k % (n : Int) := (Int.mul_ediv_add_emod k (n : Int)).symm
      have hmod_nonneg : 0 ≤ k % (n : Int) := Int.emod_nonneg k (by omega)
      have hmod_lt : k % (n : Int) < (n : Int) := Int.emod_lt_of_pos k (Int.ofNat_lt.mpr hn)
      let r : Nat := (k % (n : Int)).toNat
      have hr_eq : (r : Int) = k % (n : Int) := by omega
      have hzr : ζ ^ r = 1 := by
        have h1 : ζ ^ k = (ζ ^ (n : Int)) ^ (k / (n : Int)) * ζ ^ (r : Int) := by
          rw [← field_zpow_mul hζ0, ← field_zpow_add hζ0, hr_eq, ← hdiv]
        rw [zpow_natCast, hprim.2.1, field_one_zpow, one_mul, zpow_natCast] at h1
        exact h1.symm.trans hzk
      exact hprim.2.2 r (by omega) (by omega) hzr
  · rintro ⟨g, hg⟩ k
    dsimp only [kummerAut]
    rw [hg k]
    dsimp only [laurentScale]
    by_cases hmod : k % (n : Int) = 0
    · rw [if_pos hmod]
      have hdiv : (n : Int) * (k / (n : Int)) = k := by
        have := Int.mul_ediv_add_emod k (n : Int); omega
      have hzk : ζ ^ k = 1 := by
        rw [← hdiv, field_zpow_mul hζ0, zpow_natCast, hprim.2.1, field_one_zpow]
      rw [hzk, one_mul]
    · rw [if_neg hmod, mul_zero]

end Part2

-- ============================================================================
-- Section 4: Parts 3, 4, 5, 6 — Free Groups, Profinite Completion, Rank Invariance
-- ============================================================================

section GroupTheory

private lemma freeLift_gen {I G : Type} [Group G] (f : I → G) (x : I) :
    freeLift f (freeGen x) = f x := by
  change f x * 1 = f x
  exact mul_one (f x)

private def mkFree {I : Type} (l : List (I ⊕ I)) : FreeGrp I := Quot.mk (FreeStep I) l

private lemma freeLift_unique {I G : Type} [Group G] (f : I → G) (φ : FreeGrp I →* G)
    (h : ∀ x : I, φ (freeGen x) = f x) : φ = freeLift f := by
  apply DFunLike.ext
  intro a
  refine Quot.inductionOn a fun u => ?_
  change φ (mkFree u) = freeLift f (mkFree u)
  induction u with
  | nil => exact φ.map_one'
  | cons c t ih =>
    have hcons : mkFree (c :: t) = mkFree [c] * mkFree t := rfl
    rw [hcons, map_mul, map_mul, ih]
    congr 1
    cases c with
    | inl x => exact (h x).trans (freeLift_gen f x).symm
    | inr x =>
      have hinv : mkFree [Sum.inr x] = (freeGen x)⁻¹ := rfl
      rw [hinv, map_inv, map_inv, h x, freeLift_gen f x]

private lemma freeForget_surj {I J : Type} (p : I → Option J) (ι : J → I)
    (hsec : ∀ j : J, p (ι j) = some j) (y : FreeGrp J) :
    ∃ x : FreeGrp I, freeForget p x = y := by
  let s : FreeGrp J →* FreeGrp I := freeLift (fun j => freeGen (ι j))
  refine ⟨s y, ?_⟩
  have hcomp : (freeForget p).comp s = MonoidHom.id (FreeGrp J) := by
    have h1 := freeLift_unique (fun j => freeGen j) ((freeForget p).comp s) (fun j => by
      dsimp only [MonoidHom.comp_apply, s, freeForget]
      rw [freeLift_gen, freeLift_gen, hsec j])
    have h2 := freeLift_unique (fun j => freeGen j) (MonoidHom.id (FreeGrp J)) (fun _ => rfl)
    exact h1.trans h2.symm
  exact DFunLike.congr_fun hcomp y

private lemma freeForget_comp {I J L : Type} (p : I → Option J) (q : J → Option L) :
    freeForget (fun x => (p x).bind q) = (freeForget q).comp (freeForget p) := by
  symm
  apply freeLift_unique
  intro x
  dsimp only [MonoidHom.comp_apply, freeForget]
  rw [freeLift_gen]
  cases hp : p x with
  | none => exact (freeForget q).map_one'
  | some j => exact freeLift_gen _ j

-- Explicit S_3 group structure on FinCarrier 6 for non-abelianness
private def s3MulIdx : Fin 6 → Fin 6 → Fin 6
  | ⟨0, _⟩, y => y
  | x, ⟨0, _⟩ => x
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨5, by decide⟩
  | ⟨1, _⟩, ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩, ⟨5, _⟩ => ⟨4, by decide⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨2, _⟩, ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨2, _⟩, ⟨5, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨5, by decide⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩, ⟨4, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩, ⟨5, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩, ⟨1, _⟩ => ⟨5, by decide⟩
  | ⟨4, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩, ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩, ⟨4, _⟩ => ⟨0, by decide⟩
  | ⟨4, _⟩, ⟨5, _⟩ => ⟨1, by decide⟩
  | ⟨5, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩, ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩, ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨5, _⟩, ⟨4, _⟩ => ⟨2, by decide⟩
  | ⟨5, _⟩, ⟨5, _⟩ => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

private def s3InvIdx : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | _ => ⟨0, by decide⟩

private def instGroupS3 : Group (FinCarrier 6) where
  mul a b := ⟨s3MulIdx a.val b.val⟩
  one := ⟨⟨0, by decide⟩⟩
  inv a := ⟨s3InvIdx a.val⟩
  mul_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    change FinCarrier.mk (s3MulIdx (s3MulIdx a b) c) = FinCarrier.mk (s3MulIdx a (s3MulIdx b c))
    congr 1; revert a b c; decide
  one_mul a := by
    rcases a with ⟨a⟩
    rfl
  mul_one a := by
    rcases a with ⟨a⟩
    change FinCarrier.mk (s3MulIdx a ⟨0, by decide⟩) = FinCarrier.mk a
    congr 1; revert a; decide
  inv_mul_cancel a := by
    rcases a with ⟨a⟩
    change FinCarrier.mk (s3MulIdx (s3InvIdx a) a) = FinCarrier.mk ⟨0, by decide⟩
    congr 1; revert a; decide

private lemma freeGrp_unit_comm (a b : FreeGrp Unit) : a * b = b * a := by
  have hgen : ∀ u : FreeGrp Unit, u * freeGen () = freeGen () * u := by
    intro u
    refine Quot.inductionOn u fun l => ?_
    change mkFree l * freeGen () = freeGen () * mkFree l
    induction l with
    | nil =>
      change 1 * freeGen () = freeGen () * 1
      rw [one_mul, mul_one]
    | cons c t ih =>
      have hcons : mkFree (c :: t) = mkFree [c] * mkFree t := rfl
      rw [hcons, mul_assoc, ih, ← mul_assoc, ← mul_assoc]
      congr 1
      cases c with
      | inl x => cases x; rfl
      | inr x =>
        cases x
        change (freeGen ())⁻¹ * freeGen () = freeGen () * (freeGen ())⁻¹
        rw [inv_mul_cancel, mul_inv_cancel]
  refine Quot.inductionOn b fun l => ?_
  change a * mkFree l = mkFree l * a
  induction l with
  | nil =>
    change a * 1 = 1 * a
    rw [mul_one, one_mul]
  | cons c t ih =>
    have hcons : mkFree (c :: t) = mkFree [c] * mkFree t := rfl
    rw [hcons, ← mul_assoc, mul_assoc (mkFree [c])]
    have hc : a * mkFree [c] = mkFree [c] * a := by
      cases c with
      | inl x => cases x; exact hgen a
      | inr x =>
        cases x
        change a * (freeGen ())⁻¹ = (freeGen ())⁻¹ * a
        have h1 : freeGen () * (a * (freeGen ())⁻¹) * freeGen () =
            freeGen () * ((freeGen ())⁻¹ * a) * freeGen () := by
          rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
            ← mul_assoc (freeGen ()), mul_inv_cancel, one_mul, hgen a]
        exact mul_left_cancel (mul_right_cancel h1)
    rw [hc, mul_assoc, ih]

-- Cyclic group ℤ/kℤ on FinCarrier k (for k > 0)
private def instGroupCyclic (k : Nat) (hk : 0 < k) : Group (FinCarrier k) where
  mul a b := ⟨⟨(a.val.val + b.val.val) % k, Nat.mod_lt _ hk⟩⟩
  one := ⟨⟨0, hk⟩⟩
  inv a := ⟨⟨(k - a.val.val) % k, Nat.mod_lt _ hk⟩⟩
  mul_assoc a b c := by
    change FinCarrier.mk ⟨((a.val.val + b.val.val) % k + c.val.val) % k, _⟩ =
      FinCarrier.mk ⟨(a.val.val + (b.val.val + c.val.val) % k) % k, _⟩
    congr 1; apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul a := by
    cases a with | mk v =>
    change FinCarrier.mk ⟨(0 + v.val) % k, _⟩ = FinCarrier.mk v
    congr 1; apply Fin.ext
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt v.isLt]
  mul_one a := by
    cases a with | mk v =>
    change FinCarrier.mk ⟨(v.val + 0) % k, _⟩ = FinCarrier.mk v
    congr 1; apply Fin.ext
    dsimp only
    rw [Nat.add_zero, Nat.mod_eq_of_lt v.isLt]
  inv_mul_cancel a := by
    cases a with | mk v =>
    change FinCarrier.mk ⟨((k - v.val) % k + v.val) % k, _⟩ = FinCarrier.mk ⟨0, hk⟩
    congr 1; apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt v.isLt), Nat.mod_self]

private lemma cyclic_comm (k : Nat) (hk : 0 < k) (a b : FinCarrier k) :
    @HMul.hMul _ _ _ (@instHMul _ (instGroupCyclic k hk).toMul) a b =
    @HMul.hMul _ _ _ (@instHMul _ (instGroupCyclic k hk).toMul) b a := by
  change FinCarrier.mk _ = FinCarrier.mk _
  congr 1; apply Fin.ext
  dsimp only
  rw [Nat.add_comm]

private lemma fin_pigeonhole {m : Nat} (f : Fin (m + 1) → Fin m) :
    ∃ i j : Fin (m + 1), i.val < j.val ∧ f i = f j := by
  induction m with
  | zero => exact absurd (f ⟨0, Nat.zero_lt_one⟩).isLt (Nat.not_lt_zero _)
  | succ m ih =>
    by_cases hlast : ∃ i : Fin (m + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f ⟨m + 1, Nat.lt_succ_self _⟩
    · rcases hlast with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨m + 1, Nat.lt_succ_self _⟩, i.isLt, hi⟩
    · -- All f(0), ..., f(m) are distinct from f(m+1), so they land in a set of size m
      let lastVal := f ⟨m + 1, Nat.lt_succ_self _⟩
      let shrink : Fin (m + 1) → Fin m := fun i =>
        let v := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : v.val < lastVal.val then ⟨v.val, by omega⟩
        else ⟨v.val - 1, by
          have hne : v ≠ lastVal := fun he => hlast ⟨i, he⟩
          have hgt : lastVal.val < v.val := by
            have := Fin.val_ne_of_ne hne; omega
          omega⟩
      obtain ⟨i, j, hij, heq⟩ := ih shrink
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
      have hne_i : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ lastVal := fun he => hlast ⟨i, he⟩
      have hne_j : f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ≠ lastVal := fun he => hlast ⟨j, he⟩
      dsimp only [shrink] at heq
      apply Fin.ext
      split at heq <;> split at heq
      · have h1 := congrArg Fin.val heq; exact h1
      · have h1 := congrArg Fin.val heq; dsimp only at h1
        have h2 := Fin.val_ne_of_ne hne_j
        omega
      · have h1 := congrArg Fin.val heq; dsimp only at h1
        have h2 := Fin.val_ne_of_ne hne_i
        omega
      · have h1 := congrArg Fin.val heq; dsimp only at h1
        have h2 := Fin.val_ne_of_ne hne_i
        have h3 := Fin.val_ne_of_ne hne_j
        omega

private lemma profinite_unit_comm (a b : ProfiniteCompletion (FreeGrp Unit)) : a * b = b * a := by
  cases a with
  | mk pa ca =>
    cases b with
    | mk pb cb =>
      change ProfiniteCompletion.mk _ _ = ProfiniteCompletion.mk _ _
      congr
      funext m inst φ
      -- Find k > 0 such that (φ (freeGen ())) ^ k = 1
      let g := φ (freeGen ())
      have hex : ∃ k : Nat, 0 < k ∧ g ^ k = 1 := by
        obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole (fun t : Fin (m + 1) => (g ^ t.val).val)
        have hpow : g ^ i.val = g ^ j.val := by
          cases e1 : g ^ i.val; cases e2 : g ^ j.val
          rw [e1, e2] at heq; congr 1
        refine ⟨j.val - i.val, by omega, ?_⟩
        have h1 : g ^ i.val * g ^ (j.val - i.val) = g ^ i.val * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hij), mul_one]; exact hpow.symm
        exact mul_left_cancel h1
      rcases hex with ⟨k, hk, hgk⟩
      let _ : Group (FinCarrier k) := instGroupCyclic k hk
      let φ' : FreeGrp Unit →* FinCarrier k := freeLift (fun _ => ⟨⟨1 % k, Nat.mod_lt _ hk⟩⟩)
      let ψ : FinCarrier k →* FinCarrier m := {
        toFun := fun x => g ^ x.val.val
        map_one' := pow_zero g
        map_mul' := fun x y => by
          change g ^ ((x.val.val + y.val.val) % k) = g ^ x.val.val * g ^ y.val.val
          rw [← pow_add]
          have hdiv := (Nat.div_add_mod (x.val.val + y.val.val) k).symm
          have hpow : g ^ (x.val.val + y.val.val) = g ^ ((x.val.val + y.val.val) % k) := by
            calc g ^ (x.val.val + y.val.val)
                = g ^ (k * ((x.val.val + y.val.val) / k) + (x.val.val + y.val.val) % k) := congrArg (g ^ ·) hdiv
              _ = g ^ ((x.val.val + y.val.val) % k) := by rw [pow_add, pow_mul, hgk, one_pow, one_mul]
          exact hpow.symm
      }
      have hcomp : ψ.comp φ' = φ := by
        have h1 : ψ.comp φ' = freeLift (fun _ => g) := by
          apply freeLift_unique
          intro x; cases x
          dsimp only [MonoidHom.comp_apply, φ', ψ]
          rw [freeLift_gen]
          have hdiv := (Nat.div_add_mod 1 k).symm
          have hpow : g ^ 1 = g ^ (1 % k) := by
            calc g ^ 1 = g ^ (k * (1 / k) + 1 % k) := congrArg (g ^ ·) hdiv
              _ = g ^ (1 % k) := by rw [pow_add, pow_mul, hgk, one_pow, one_mul]
          change g ^ (1 % k) = g
          rw [← hpow, pow_one]
        have h2 : φ = freeLift (fun _ => g) := freeLift_unique (fun _ => g) φ (fun x => by cases x; rfl)
        exact h1.trans h2.symm
      have hca := ca φ' ψ
      have hcb := cb φ' ψ
      rw [hcomp] at hca hcb
      dsimp only
      rw [hca, hcb, ← map_mul ψ, ← map_mul ψ, cyclic_comm k hk]

-- Rank invariance via counting homomorphisms into ℤ/2ℤ (FinCarrier 2)
private def instGroupZ2 : Group (FinCarrier 2) := instGroupCyclic 2 (by decide)

private def encodeZ2 : ∀ k, (Fin k → FinCarrier 2) → Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, f =>
    let r := encodeZ2 k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b := (f ⟨k, Nat.lt_succ_self k⟩).val.val
    ⟨r.val * 2 + b, by
      have hr := r.isLt
      have hb := (f ⟨k, Nat.lt_succ_self k⟩).val.isLt
      have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega⟩

private def decodeZ2 : ∀ k, Fin (2 ^ k) → (Fin k → FinCarrier 2)
  | 0, _, i => absurd i.isLt (Nat.not_lt_zero _)
  | k + 1, n, i =>
    if h : i.val < k then
      decodeZ2 k ⟨n.val / 2, by
        have hn := n.isLt
        have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        omega⟩ ⟨i.val, h⟩
    else
      ⟨⟨n.val % 2, Nat.mod_lt _ (by decide)⟩⟩

private lemma rank_invariance_aux : ∀ m n : Nat,
    (∃ (f : (Fin m → FinCarrier 2) → (Fin n → FinCarrier 2))
       (g : (Fin n → FinCarrier 2) → (Fin m → FinCarrier 2)),
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) → m = n := by
  have hdec_enc : ∀ k (f : Fin k → FinCarrier 2), decodeZ2 k (encodeZ2 k f) = f := by
    intro k
    induction k with
    | zero => intro f; funext i; exact absurd i.isLt (Nat.not_lt_zero _)
    | succ k ih =>
      intro f; funext i
      dsimp only [encodeZ2, decodeZ2]
      by_cases hi : i.val < k
      · rw [dif_pos hi]
        have hb := (f ⟨k, Nat.lt_succ_self k⟩).val.isLt
        have hdiv : ((encodeZ2 k fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val * 2 +
            (f ⟨k, Nat.lt_succ_self k⟩).val.val) / 2 =
            (encodeZ2 k fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val := by omega
        have h1 : decodeZ2 k ⟨((encodeZ2 k fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val * 2 +
            (f ⟨k, Nat.lt_succ_self k⟩).val.val) / 2, by
            have := (encodeZ2 k fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt; omega⟩ ⟨i.val, hi⟩ =
            decodeZ2 k (encodeZ2 k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) ⟨i.val, hi⟩ :=
          congrFun (congrArg (decodeZ2 k) (Fin.ext hdiv)) ⟨i.val, hi⟩
        rw [h1, ih]
      · rw [dif_neg hi]
        have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
        subst hik
        have hb := (f ⟨k, Nat.lt_succ_self k⟩).val.isLt
        have hval : (⟨((encodeZ2 k fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val * 2 +
            (f ⟨k, Nat.lt_succ_self k⟩).val.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
            (f ⟨k, Nat.lt_succ_self k⟩).val := Fin.ext (by dsimp only; omega)
        exact (congrArg FinCarrier.mk hval).trans (by cases f ⟨k, Nat.lt_succ_self k⟩; rfl)
  have henc_dec : ∀ k (x : Fin (2 ^ k)), encodeZ2 k (decodeZ2 k x) = x := by
    intro k
    induction k with
    | zero => intro x; apply Fin.ext; have := x.isLt; omega
    | succ k ih =>
      intro x
      apply Fin.ext
      dsimp only [encodeZ2, decodeZ2]
      have hsub : (fun i : Fin k => if h : i.val < k then
          decodeZ2 k ⟨x.val / 2, by have := x.isLt; have := Nat.pow_succ 2 k; omega⟩ ⟨i.val, h⟩
          else ⟨⟨x.val % 2, Nat.mod_lt _ (by decide)⟩⟩) =
          decodeZ2 k ⟨x.val / 2, by have := x.isLt; have := Nat.pow_succ 2 k; omega⟩ := by
        funext i; rw [dif_pos i.isLt]
      rw [hsub, ih, dif_neg (Nat.lt_irrefl k)]
      dsimp only
      omega
  have henc_inj : ∀ k {a b : Fin k → FinCarrier 2}, encodeZ2 k a = encodeZ2 k b → a = b := by
    intro k a b h
    rw [← hdec_enc k a, ← hdec_enc k b, h]
  have hdec_inj : ∀ k {x y : Fin (2 ^ k)}, decodeZ2 k x = decodeZ2 k y → x = y := by
    intro k x y h
    rw [← henc_dec k x, ← henc_dec k y, h]
  have hle_of_inj : ∀ {a b : Nat} (φ : Fin a → Fin b), (∀ x y, φ x = φ y → x = y) → a ≤ b := by
    intro a b φ hinj
    by_contra hgt
    have hlt : b + 1 ≤ a := by omega
    let ψ : Fin (b + 1) → Fin b := fun i => φ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlt⟩
    obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole ψ
    have := hinj _ _ heq
    have hval := congrArg Fin.val this
    dsimp only at hval
    omega
  intro m n ⟨f, g, hgf, hfg⟩
  have hle1 : 2 ^ m ≤ 2 ^ n :=
    hle_of_inj (fun x => encodeZ2 n (f (decodeZ2 m x))) (fun x y h => by
      have h1 := henc_inj n h
      have h2 : decodeZ2 m x = decodeZ2 m y := by
        rw [← hgf (decodeZ2 m x), ← hgf (decodeZ2 m y), h1]
      exact hdec_inj m h2)
  have hle2 : 2 ^ n ≤ 2 ^ m :=
    hle_of_inj (fun x => encodeZ2 m (g (decodeZ2 n x))) (fun x y h => by
      have h1 := henc_inj m h
      have h2 : decodeZ2 n x = decodeZ2 n y := by
        rw [← hfg (decodeZ2 n x), ← hfg (decodeZ2 n y), h1]
      exact hdec_inj n h2)
  have heq : 2 ^ m = 2 ^ n := Nat.le_antisymm hle1 hle2
  by_contra hne
  have hlt_pow : ∀ {a b : Nat}, a < b → 2 ^ a < 2 ^ b := by
    intro a b hab
    induction hab with
    | refl =>
      have : 0 < 2 ^ a := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
    | step _ ih =>
      rw [Nat.pow_succ]; omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact Nat.ne_of_lt (hlt_pow hlt) heq
  · exact Nat.ne_of_gt (hlt_pow hlt) heq

private lemma rank_invariance (m n : Nat) (hne : m ≠ n) :
    ¬ GrpIso (FreeGrp (Fin m)) (FreeGrp (Fin n)) := by
  rintro ⟨φ, hinj, hsurj⟩
  apply hne
  let _ : Group (FinCarrier 2) := instGroupZ2
  -- Define inverse ψ : FreeGrp (Fin n) →* FreeGrp (Fin m)
  let invFun : FreeGrp (Fin n) → FreeGrp (Fin m) := fun y => Classical.choose (hsurj y)
  have hinv_spec : ∀ y, φ (invFun y) = y := fun y => Classical.choose_spec (hsurj y)
  let ψ : FreeGrp (Fin n) →* FreeGrp (Fin m) := {
    toFun := invFun
    map_one' := hinj _ _ (by rw [hinv_spec, map_one])
    map_mul' := fun a b => hinj _ _ (by rw [hinv_spec, map_mul, hinv_spec, hinv_spec])
  }
  have hψφ : ∀ x, ψ (φ x) = x := fun x => hinj _ _ (hinv_spec (φ x))
  have hφψ : ∀ y, φ (ψ y) = y := hinv_spec
  apply rank_invariance_aux m n
  refine ⟨fun u j => (freeLift u).comp ψ (freeGen j),
          fun v i => (freeLift v).comp φ (freeGen i), ?_, ?_⟩
  · intro u; funext i
    have hcomp : ((freeLift u).comp ψ).comp φ = freeLift u := by
      apply freeLift_unique
      intro k
      dsimp only [MonoidHom.comp_apply]
      rw [hψφ, freeLift_gen]
    have h1 := freeLift_unique (fun j => freeLift u (ψ (freeGen j))) ((freeLift u).comp ψ) (fun _ => rfl)
    dsimp only [MonoidHom.comp_apply]
    rw [← h1]
    exact (DFunLike.congr_fun hcomp (freeGen i)).trans (freeLift_gen u i)
  · intro v; funext j
    have hcomp : ((freeLift v).comp φ).comp ψ = freeLift v := by
      apply freeLift_unique
      intro k
      dsimp only [MonoidHom.comp_apply]
      rw [hφψ, freeLift_gen]
    have h1 := freeLift_unique (fun i => freeLift v (φ (freeGen i))) ((freeLift v).comp φ) (fun _ => rfl)
    dsimp only [MonoidHom.comp_apply]
    rw [← h1]
    exact (DFunLike.congr_fun hcomp (freeGen j)).trans (freeLift_gen v j)

end GroupTheory

end OMA.S_mo_206362

theorem OMA.solution : type_of% @OMA.S_mo_206362.main := by
  open OMA.S_mo_206362 in
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ⟨?_, ?_⟩, ?_⟩⟩
  · -- Part 1
    intro K _ _
    exact ⟨laurent_inv_exists,
           fun n hn => ⟨laurentScale_inj n hn, laurentScale_add n hn, laurentScale_mul n hn⟩,
           fun n hn => ⟨puiseuxRoot_pow_eq_X n hn, puiseuxRoot_isAlg n hn⟩,
           puiseuxRoot_not_laurent⟩
  · -- Part 2
    intro K _ n hn ζ hprim
    have hζ0 : ζ ≠ 0 := by
      intro h0
      cases n with
      | zero => exact absurd hn (Nat.not_lt_zero _)
      | succ m =>
        have hp := hprim.2.1
        rw [h0, pow_succ, mul_zero] at hp
        have ⟨a, b, hab⟩ := exists_pair_ne K
        apply hab
        calc a = a * 1 := (mul_one a).symm
          _ = a * 0 := by rw [← hp]
          _ = 0 := mul_zero a
          _ = b * 0 := (mul_zero b).symm
          _ = b * 1 := by rw [hp]
          _ = b := mul_one b
    exact ⟨fun f g => ⟨kummerAut_add ζ f g, kummerAut_mul ζ hζ0 f g⟩,
           kummerAut_inv ζ hζ0,
           kummerAut_faithful n ζ hprim,
           kummerAut_fixed n hn ζ hprim⟩
  · -- Part 3a
    intro I G _ f
    exact ⟨freeLift_gen f, freeLift_unique f⟩
  · -- Part 3b
    intro I m _ f x
    exact freeLift_gen f x
  · -- Part 4a
    intro I J p ι hsec y
    exact freeForget_surj p ι hsec y
  · -- Part 4b
    intro I J L p q
    exact freeForget_comp p q
  · -- Part 5
    intro I m _ p ι hsec
    let φ : FreeGrp I →* FinCarrier m := freeLift (fun x => match p x with | some j => j | none => 1)
    have hφ_surj : ∀ y : FinCarrier m, ∃ x : FreeGrp I, φ x = y := fun y =>
      ⟨freeGen (ι y), by dsimp only [φ]; rw [freeLift_gen, hsec y]⟩
    refine ⟨⟨φ, hφ_surj⟩, ⟨profiniteEval m φ, fun y => ?_⟩⟩
    obtain ⟨x, hx⟩ := hφ_surj y
    exact ⟨toProfinite (FreeGrp I) x, hx⟩
  · -- Part 6a: non-abelianness for |I| ≥ 2
    intro I _ x y hxy
    let _ : Group (FinCarrier 6) := instGroupS3
    let φ : FreeGrp I →* FinCarrier 6 := freeLift (fun z =>
      if z = x then ⟨⟨1, by decide⟩⟩
      else if z = y then ⟨⟨3, by decide⟩⟩
      else ⟨⟨0, by decide⟩⟩)
    have hφx : φ (freeGen x) = ⟨⟨1, by decide⟩⟩ := by
      dsimp only [φ]; rw [freeLift_gen, if_pos rfl]
    have hφy : φ (freeGen y) = ⟨⟨3, by decide⟩⟩ := by
      dsimp only [φ]; rw [freeLift_gen, if_neg hxy.symm, if_pos rfl]
    have hne_s3 : φ (freeGen x * freeGen y) ≠ φ (freeGen y * freeGen x) := by
      rw [map_mul, map_mul, hφx, hφy]
      decide
    have hne_free : freeGen x * freeGen y ≠ freeGen y * freeGen x :=
      fun h => hne_s3 (congrArg φ h)
    have hne_prof : toProfinite (FreeGrp I) (freeGen x) * toProfinite (FreeGrp I) (freeGen y) ≠
        toProfinite (FreeGrp I) (freeGen y) * toProfinite (FreeGrp I) (freeGen x) := by
      intro h
      have h1 := congrArg (profiniteEval 6 φ) h
      rw [← map_mul (toProfinite (FreeGrp I)), ← map_mul (toProfinite (FreeGrp I))] at h1
      exact hne_s3 h1
    refine ⟨⟨freeGen x, freeGen y, hne_free⟩,
            ⟨toProfinite (FreeGrp I) (freeGen x), toProfinite (FreeGrp I) (freeGen y), hne_prof⟩, ?_⟩
    rintro ⟨ψ, hinj, _⟩
    apply hne_prof
    apply hinj
    rw [map_mul, map_mul, profinite_unit_comm]
  · -- Part 6b1
    exact freeGrp_unit_comm
  · -- Part 6b2
    exact profinite_unit_comm
  · -- Part 6c
    exact rank_invariance
