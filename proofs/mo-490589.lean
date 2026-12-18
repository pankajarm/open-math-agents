import OMAStatements.S_mo_490589
import Mathlib.Tactic.Ring

namespace OMA.S_mo_490589_Proof

open OMA.S_mo_490589

private lemma qInt_add {K : Type} [Field K] (q : K) (a b : ℕ) :
    qInt q (a + b) = q ^ a * qInt q b + qInt q a := by
  unfold qInt
  rw [Finset.sum_range_add, Finset.mul_sum, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]

private lemma qBinom_eq_zero_of_lt {K : Type} [Field K] (q : K) :
    ∀ n k : ℕ, n < k → qBinom q n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      rw [qBinom, qBinom_eq_zero_of_lt q n (k + 1) (by omega),
        qBinom_eq_zero_of_lt q n k (by omega)]
      simp

private lemma qBinom_zero {K : Type} [Field K] (q : K) : ∀ n : ℕ, qBinom q n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private lemma qBinom_self {K : Type} [Field K] (q : K) : ∀ n : ℕ, qBinom q n n = 1
  | 0 => rfl
  | n + 1 => by
      rw [qBinom, qBinom_eq_zero_of_lt q n (n + 1) (Nat.lt_succ_self n), qBinom_self q n]
      simp

private lemma qBinom_mul_qFact {K : Type} [Field K] (q : K) :
    ∀ n k : ℕ, k ≤ n → qBinom q n k * qFact q k * qFact q (n - k) = qFact q n
  | 0, 0, _ => by simp [qBinom, qFact]
  | 0, k + 1, hk => by omega
  | n + 1, 0, _ => by simp [qBinom, qFact]
  | n + 1, k + 1, hk => by
      have hk' : k ≤ n := Nat.le_of_succ_le_succ hk
      by_cases hkn : k + 1 ≤ n
      · have ih1 := qBinom_mul_qFact q n (k + 1) hkn
        have ih2 := qBinom_mul_qFact q n k hk'
        have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [qBinom, add_mul, add_mul]
        have hterm1 :
            q ^ (k + 1) * qBinom q n (k + 1) * qFact q (k + 1) * qFact q (n + 1 - (k + 1)) =
              q ^ (k + 1) * qInt q (n - k) * qFact q n := by
          have hfq : qFact q (n + 1 - (k + 1)) = qFact q (n - (k + 1)) * qInt q (n - k) := by
            conv_lhs => rw [hsub, qFact]
            rw [← hsub2]
          rw [hfq]
          calc
            q ^ (k + 1) * qBinom q n (k + 1) * qFact q (k + 1) * (qFact q (n - (k + 1)) * qInt q (n - k))
                = q ^ (k + 1) * qInt q (n - k) * (qBinom q n (k + 1) * qFact q (k + 1) * qFact q (n - (k + 1))) := by ring
            _ = q ^ (k + 1) * qInt q (n - k) * qFact q n := by rw [ih1]
        have hterm2 :
            qBinom q n k * qFact q (k + 1) * qFact q (n + 1 - (k + 1)) =
              qInt q (k + 1) * qFact q n := by
          have hsub3 : n + 1 - (k + 1) = n - k := by omega
          rw [hsub3, qFact]
          calc
            qBinom q n k * (qFact q k * qInt q (k + 1)) * qFact q (n - k)
                = qInt q (k + 1) * (qBinom q n k * qFact q k * qFact q (n - k)) := by ring
            _ = qInt q (k + 1) * qFact q n := by rw [ih2]
        rw [hterm1, hterm2, ← add_mul, ← qInt_add]
        have hadd : k + 1 + (n - k) = n + 1 := by omega
        rw [hadd, qFact, mul_comm]
      · have hkeq : k = n := by omega
        subst hkeq
        rw [qBinom_self, Nat.sub_self, qFact]
        ring

private lemma qInt_ne_zero {K : Type} [Field K] {v : K} (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) : qInt (v ^ 2) n ≠ 0 := by
  intro h0
  have hmul : (v ^ 2 - 1) * qInt (v ^ 2) n = (v ^ 2) ^ n - 1 := by
    unfold qInt
    clear hn h0
    induction n with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  rw [h0, mul_zero] at hmul
  have hpow : v ^ (2 * n) = 1 := by
    rw [pow_mul]
    exact sub_eq_zero.mp hmul.symm
  exact hv (2 * n) (by omega) hpow

private lemma qFact_ne_zero {K : Type} [Field K] {v : K} (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1)
    (n : ℕ) : qFact (v ^ 2) n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
      rw [qFact]
      exact mul_ne_zero ih (qInt_ne_zero hv (Nat.succ_pos n))

private lemma qBinom_pascal2 {K : Type} [Field K] {v : K} (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1)
    (n k : ℕ) (hk : k ≤ n) :
    qBinom (v ^ 2) (n + 1) (k + 1) =
      qBinom (v ^ 2) n (k + 1) + (v ^ 2) ^ (n - k) * qBinom (v ^ 2) n k := by
  have hne : qFact (v ^ 2) (k + 1) * qFact (v ^ 2) (n - k) ≠ 0 :=
    mul_ne_zero (qFact_ne_zero hv (k + 1)) (qFact_ne_zero hv (n - k))
  apply mul_right_cancel₀ hne
  have hlhs : qBinom (v ^ 2) (n + 1) (k + 1) * (qFact (v ^ 2) (k + 1) * qFact (v ^ 2) (n - k)) =
      qFact (v ^ 2) (n + 1) := by
    have h := qBinom_mul_qFact (v ^ 2) (n + 1) (k + 1) (Nat.succ_le_succ hk)
    rw [Nat.add_sub_add_right] at h
    simpa [mul_assoc] using h
  rw [hlhs, add_mul]
  by_cases hkn : k + 1 ≤ n
  · have h1 : qBinom (v ^ 2) n (k + 1) * (qFact (v ^ 2) (k + 1) * qFact (v ^ 2) (n - k)) =
        qInt (v ^ 2) (n - k) * qFact (v ^ 2) n := by
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hb := qBinom_mul_qFact (v ^ 2) n (k + 1) hkn
      have hfq : qFact (v ^ 2) (n - k) = qFact (v ^ 2) (n - (k + 1)) * qInt (v ^ 2) (n - k) := by
        conv_lhs => rw [hsub, qFact]
        rw [← hsub]
      rw [hfq]
      calc
        qBinom (v ^ 2) n (k + 1) * (qFact (v ^ 2) (k + 1) * (qFact (v ^ 2) (n - (k + 1)) * qInt (v ^ 2) (n - k)))
            = qInt (v ^ 2) (n - k) * (qBinom (v ^ 2) n (k + 1) * qFact (v ^ 2) (k + 1) * qFact (v ^ 2) (n - (k + 1))) := by ring
        _ = qInt (v ^ 2) (n - k) * qFact (v ^ 2) n := by rw [hb]
    have h2 : (v ^ 2) ^ (n - k) * qBinom (v ^ 2) n k * (qFact (v ^ 2) (k + 1) * qFact (v ^ 2) (n - k)) =
        (v ^ 2) ^ (n - k) * qInt (v ^ 2) (k + 1) * qFact (v ^ 2) n := by
      have hb := qBinom_mul_qFact (v ^ 2) n k hk
      rw [qFact]
      calc
        (v ^ 2) ^ (n - k) * qBinom (v ^ 2) n k * (qFact (v ^ 2) k * qInt (v ^ 2) (k + 1) * qFact (v ^ 2) (n - k))
            = (v ^ 2) ^ (n - k) * qInt (v ^ 2) (k + 1) * (qBinom (v ^ 2) n k * qFact (v ^ 2) k * qFact (v ^ 2) (n - k)) := by ring
        _ = (v ^ 2) ^ (n - k) * qInt (v ^ 2) (k + 1) * qFact (v ^ 2) n := by rw [hb]
    rw [h1, h2, ← add_mul, add_comm (qInt (v ^ 2) (n - k)), ← qInt_add]
    have hadd : (n - k) + (k + 1) = n + 1 := by omega
    rw [hadd, qFact, mul_comm]
  · have hkeq : k = n := by omega
    subst hkeq
    rw [qBinom_eq_zero_of_lt (v ^ 2) k (k + 1) (Nat.lt_succ_self k), qBinom_self, Nat.sub_self,
      pow_zero, qFact]
    ring

private lemma qBinom_vandermonde {K : Type} [Field K] {v : K} (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) :
    ∀ n₁ n₂ k : ℕ,
      qBinom (v ^ 2) (n₁ + n₂) k =
        ∑ k₂ ∈ Finset.range (n₂ + 1),
          if k₂ ≤ k then
            (v ^ 2) ^ (k₂ * (n₁ - (k - k₂))) * qBinom (v ^ 2) n₁ (k - k₂) * qBinom (v ^ 2) n₂ k₂
          else 0 := by
  intro n₁ n₂
  induction n₂ with
  | zero =>
      intro k
      simp [qBinom_zero]
  | succ n₂ ih =>
      intro k
      cases k with
      | zero =>
          simp [qBinom_zero]
      | succ k =>
          by_cases hkn : k ≤ n₁ + n₂
          · rw [show n₁ + (n₂ + 1) = (n₁ + n₂) + 1 by omega, qBinom_pascal2 hv (n₁ + n₂) k hkn,
              ih (k + 1), ih k]
            conv_rhs => rw [Finset.sum_range_succ']
            simp only [Nat.zero_le, ↓reduceIte, zero_mul, pow_zero, one_mul, Nat.sub_zero,
              qBinom_zero, mul_one]
            have hsplit :
                (∑ j ∈ Finset.range (n₂ + 1),
                  if j + 1 ≤ k + 1 then
                    (v ^ 2) ^ ((j + 1) * (n₁ - (k + 1 - (j + 1)))) * qBinom (v ^ 2) n₁ (k + 1 - (j + 1)) *
                      qBinom (v ^ 2) (n₂ + 1) (j + 1)
                  else 0) =
                (∑ j ∈ Finset.range (n₂ + 1),
                  if j + 1 ≤ k + 1 then
                    (v ^ 2) ^ ((j + 1) * (n₁ - (k - j))) * qBinom (v ^ 2) n₁ (k - j) *
                      qBinom (v ^ 2) n₂ (j + 1)
                  else 0) +
                (∑ j ∈ Finset.range (n₂ + 1),
                  if j ≤ k then
                    (v ^ 2) ^ (n₁ + n₂ - k) *
                      ((v ^ 2) ^ (j * (n₁ - (k - j))) * qBinom (v ^ 2) n₁ (k - j) * qBinom (v ^ 2) n₂ j)
                  else 0) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro j hj
              have hjn : j ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              by_cases hjk : j ≤ k
              · have hj1 : j + 1 ≤ k + 1 := Nat.succ_le_succ hjk
                simp only [hj1, hjk, ↓reduceIte, Nat.add_sub_add_right]
                rw [qBinom_pascal2 hv n₂ j hjn, mul_add]
                congr 1
                by_cases hkj : k - j ≤ n₁
                · have hexp : (j + 1) * (n₁ - (k - j)) + (n₂ - j) =
                      (n₁ + n₂ - k) + j * (n₁ - (k - j)) := by
                    rw [add_mul, one_mul]
                    omega
                  calc
                    (v ^ 2) ^ ((j + 1) * (n₁ - (k - j))) * qBinom (v ^ 2) n₁ (k - j) *
                        ((v ^ 2) ^ (n₂ - j) * qBinom (v ^ 2) n₂ j)
                        = (v ^ 2) ^ ((j + 1) * (n₁ - (k - j)) + (n₂ - j)) *
                            qBinom (v ^ 2) n₁ (k - j) * qBinom (v ^ 2) n₂ j := by
                          rw [pow_add]; ring
                    _ = (v ^ 2) ^ (n₁ + n₂ - k) *
                          ((v ^ 2) ^ (j * (n₁ - (k - j))) * qBinom (v ^ 2) n₁ (k - j) * qBinom (v ^ 2) n₂ j) := by
                          rw [hexp, pow_add]; ring
                · have h0 : qBinom (v ^ 2) n₁ (k - j) = 0 := qBinom_eq_zero_of_lt (v ^ 2) n₁ (k - j) (by omega)
                  simp [h0]
              · have hj1 : ¬ j + 1 ≤ k + 1 := by omega
                simp [hjk, hj1]
            rw [hsplit, Finset.mul_sum]
            simp only [mul_ite, mul_zero]
            have h0 :
                (∑ x ∈ Finset.range (n₂ + 1),
                  if x ≤ k + 1 then
                    (v ^ 2) ^ (x * (n₁ - (k + 1 - x))) * qBinom (v ^ 2) n₁ (k + 1 - x) * qBinom (v ^ 2) n₂ x
                  else 0) =
                (∑ j ∈ Finset.range (n₂ + 1),
                  if j + 1 ≤ k + 1 then
                    (v ^ 2) ^ ((j + 1) * (n₁ - (k - j))) * qBinom (v ^ 2) n₁ (k - j) * qBinom (v ^ 2) n₂ (j + 1)
                  else 0) +
                qBinom (v ^ 2) n₁ (k + 1) := by
              rw [Finset.sum_range_succ']
              simp only [Nat.zero_le, ↓reduceIte, zero_mul, pow_zero, one_mul, Nat.sub_zero,
                qBinom_zero, mul_one]
              congr 1
              rw [Finset.sum_range_succ]
              have hlast : qBinom (v ^ 2) n₂ (n₂ + 1) = 0 :=
                qBinom_eq_zero_of_lt (v ^ 2) n₂ (n₂ + 1) (Nat.lt_succ_self n₂)
              simp only [hlast, mul_zero, ite_self, add_zero]
              apply Finset.sum_congr rfl
              intro j _
              simp only [Nat.add_sub_add_right]
            rw [h0]
            ring
          · have hlt : n₁ + (n₂ + 1) < k + 1 := by omega
            rw [qBinom_eq_zero_of_lt (v ^ 2) (n₁ + (n₂ + 1)) (k + 1) hlt]
            symm
            apply Finset.sum_eq_zero
            intro k₂ hk₂
            have hk2le : k₂ ≤ n₂ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
            by_cases hk2k : k₂ ≤ k + 1
            · simp only [hk2k, ↓reduceIte]
              have hlt1 : n₁ < k + 1 - k₂ := by omega
              rw [qBinom_eq_zero_of_lt (v ^ 2) n₁ (k + 1 - k₂) hlt1]
              simp
            · simp [hk2k]

private lemma part1 {K : Type} [Field K] (v : K) (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) :
    (∀ n k : ℕ, k ≤ n → qBinom (v ^ 2) n k * qFact (v ^ 2) k * qFact (v ^ 2) (n - k) = qFact (v ^ 2) n) ∧
    (∀ f g h : ℕ →₀ K, hallMul (v ^ 2) (hallMul (v ^ 2) f g) h = hallMul (v ^ 2) f (hallMul (v ^ 2) g h)) ∧
    (∀ f : ℕ →₀ K, hallMul (v ^ 2) (Finsupp.single 0 1) f = f ∧ hallMul (v ^ 2) f (Finsupp.single 0 1) = f) ∧
    (∃ Φ : (ℕ →₀ K) ≃ (ℕ →₀ K),
      (∀ n : ℕ, Φ (Finsupp.single n 1) = Finsupp.single n (qFact (v ^ 2) n)) ∧
      (∀ f g : ℕ →₀ K, Φ (f + g) = Φ f + Φ g) ∧
      (∀ (c : K) (f : ℕ →₀ K), Φ (c • f) = c • Φ f) ∧
      (∀ a b : ℕ, Φ (Finsupp.single (a + b) 1) =
        hallMul (v ^ 2) (Φ (Finsupp.single a 1)) (Φ (Finsupp.single b 1)))) := by
  have hq : ∀ n k : ℕ, k ≤ n → qBinom (v ^ 2) n k * qFact (v ^ 2) k * qFact (v ^ 2) (n - k) = qFact (v ^ 2) n :=
    qBinom_mul_qFact (v ^ 2)
  have hhall_assoc_coeff : ∀ a b c : ℕ,
      qBinom (v ^ 2) (a + b + c) (a + b) * qBinom (v ^ 2) (a + b) a =
      qBinom (v ^ 2) (a + (b + c)) a * qBinom (v ^ 2) (b + c) b := by
    intro a b c
    have hne : qFact (v ^ 2) a * qFact (v ^ 2) b * qFact (v ^ 2) c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (qFact_ne_zero hv a) (qFact_ne_zero hv b)) (qFact_ne_zero hv c)
    apply mul_right_cancel₀ hne
    have h1 := hq (a + b + c) (a + b) (by omega)
    have h2 := hq (a + b) a (by omega)
    have h3 := hq (a + (b + c)) a (by omega)
    have h4 := hq (b + c) b (by omega)
    rw [show a + b + c - (a + b) = c by omega] at h1
    rw [show a + b - a = b by omega] at h2
    rw [show a + (b + c) - a = b + c by omega] at h3
    rw [show b + c - b = c by omega] at h4
    calc
      qBinom (v ^ 2) (a + b + c) (a + b) * qBinom (v ^ 2) (a + b) a * (qFact (v ^ 2) a * qFact (v ^ 2) b * qFact (v ^ 2) c)
          = qBinom (v ^ 2) (a + b + c) (a + b) * (qBinom (v ^ 2) (a + b) a * qFact (v ^ 2) a * qFact (v ^ 2) b) * qFact (v ^ 2) c := by ring
      _ = qBinom (v ^ 2) (a + b + c) (a + b) * qFact (v ^ 2) (a + b) * qFact (v ^ 2) c := by rw [h2]
      _ = qFact (v ^ 2) (a + b + c) := h1
      _ = qFact (v ^ 2) (a + (b + c)) := by rw [add_assoc]
      _ = qBinom (v ^ 2) (a + (b + c)) a * qFact (v ^ 2) a * qFact (v ^ 2) (b + c) := h3.symm
      _ = qBinom (v ^ 2) (a + (b + c)) a * qFact (v ^ 2) a * (qBinom (v ^ 2) (b + c) b * qFact (v ^ 2) b * qFact (v ^ 2) c) := by rw [h4]
      _ = qBinom (v ^ 2) (a + (b + c)) a * qBinom (v ^ 2) (b + c) b * (qFact (v ^ 2) a * qFact (v ^ 2) b * qFact (v ^ 2) c) := by ring
  refine ⟨hq, ?_, ?_, ?_⟩
  · intro f g h
    have hhall_add_left : ∀ a b c : ℕ →₀ K, hallMul (v ^ 2) (a + b) c = hallMul (v ^ 2) a c + hallMul (v ^ 2) b c := by
      intro a b c; unfold hallMul
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun p c₁ c₂ => by
        rw [← Finsupp.sum_add]; apply Finset.sum_congr rfl; intro q _; dsimp only; rw [mul_add, add_mul, Finsupp.single_add])]
    have hhall_add_right : ∀ a b c : ℕ →₀ K, hallMul (v ^ 2) a (b + c) = hallMul (v ^ 2) a b + hallMul (v ^ 2) a c := by
      intro a b c; unfold hallMul
      rw [← Finsupp.sum_add]; apply Finset.sum_congr rfl; intro p _; dsimp only
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun q c₁ c₂ => by rw [mul_add, Finsupp.single_add])]
    induction f using Finsupp.induction with
    | zero => simp [hallMul]
    | single_add a ca f₁ _ _ ihf =>
        rw [hhall_add_left, hhall_add_left, hhall_add_left, ihf]; congr 1; clear ihf
        induction g using Finsupp.induction with
        | zero => simp [hallMul]
        | single_add b cb g₁ _ _ ihg =>
            rw [hhall_add_right, hhall_add_left, hhall_add_left, hhall_add_right, ihg]; congr 1; clear ihg
            induction h using Finsupp.induction with
            | zero => simp [hallMul]
            | single_add c cc h₁ _ _ ihh =>
                rw [hhall_add_right, hhall_add_right, hhall_add_right, ihh]; congr 1; clear ihh
                unfold hallMul
                rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                  Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                  Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                  Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
                congr 1
                · exact add_assoc a b c
                · calc
                  qBinom (v ^ 2) (a + b + c) (a + b) * (qBinom (v ^ 2) (a + b) a * ca * cb) * cc
                      = (qBinom (v ^ 2) (a + b + c) (a + b) * qBinom (v ^ 2) (a + b) a) * (ca * cb * cc) := by ring
                  _ = (qBinom (v ^ 2) (a + (b + c)) a * qBinom (v ^ 2) (b + c) b) * (ca * cb * cc) := by rw [hhall_assoc_coeff]
                  _ = qBinom (v ^ 2) (a + (b + c)) a * ca * (qBinom (v ^ 2) (b + c) b * cb * cc) := by ring
  · intro f
    constructor
    · unfold hallMul
      rw [Finsupp.sum_single_index (by simp)]
      simp only [zero_add, qBinom_zero, one_mul, Finsupp.sum_single]
    · unfold hallMul
      conv_lhs =>
        arg 2
        ext a ca
        rw [Finsupp.sum_single_index (by simp)]
      simp only [add_zero, qBinom_self, one_mul, mul_one, Finsupp.sum_single]
  · let Φ : (ℕ →₀ K) ≃ (ℕ →₀ K) :=
      { toFun := fun f =>
          Finsupp.ofSupportFinite (fun n => qFact (v ^ 2) n * f n)
            (f.support.finite_toSet.subset (fun n hn => by
              simp only [Function.mem_support, ne_eq] at hn
              simp only [Finset.mem_coe, Finsupp.mem_support_iff, ne_eq]
              intro h0; exact hn (by rw [h0, mul_zero])))
        invFun := fun f =>
          Finsupp.ofSupportFinite (fun n => (qFact (v ^ 2) n)⁻¹ * f n)
            (f.support.finite_toSet.subset (fun n hn => by
              simp only [Function.mem_support, ne_eq] at hn
              simp only [Finset.mem_coe, Finsupp.mem_support_iff, ne_eq]
              intro h0; exact hn (by rw [h0, mul_zero])))
        left_inv := fun f => by
          ext n
          change (qFact (v ^ 2) n)⁻¹ * (qFact (v ^ 2) n * f n) = f n
          exact inv_mul_cancel_left₀ (qFact_ne_zero hv n) (f n)
        right_inv := fun f => by
          ext n
          change qFact (v ^ 2) n * ((qFact (v ^ 2) n)⁻¹ * f n) = f n
          exact mul_inv_cancel_left₀ (qFact_ne_zero hv n) (f n) }
    have hΦ_single : ∀ n : ℕ, Φ (Finsupp.single n 1) = Finsupp.single n (qFact (v ^ 2) n) := by
      intro n
      ext m
      change qFact (v ^ 2) m * Finsupp.single n (1 : K) m = Finsupp.single n (qFact (v ^ 2) n) m
      by_cases hmn : m = n
      · subst hmn; simp
      · simp [Finsupp.single_apply, Ne.symm hmn]
    refine ⟨Φ, hΦ_single, ?_, ?_, ?_⟩
    · intro f g
      ext n
      change qFact (v ^ 2) n * (f n + g n) = qFact (v ^ 2) n * f n + qFact (v ^ 2) n * g n
      ring
    · intro c f
      ext n
      change qFact (v ^ 2) n * (c * f n) = c * (qFact (v ^ 2) n * f n)
      ring
    · intro a b
      rw [hΦ_single a, hΦ_single b, hΦ_single (a + b)]
      unfold hallMul
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      congr 1
      have h := hq (a + b) a (Nat.le_add_right a b)
      rw [Nat.add_sub_cancel_left] at h
      exact h.symm

private lemma obComul_add {K : Type} [Field K] (v : K) (f g : ℤ × ℕ →₀ K) :
    obComul v (f + g) = obComul v f + obComul v g := by
  unfold obComul
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_add, Finsupp.single_add]

private lemma obTensorMul_add_left {K : Type} [Field K] (v : K)
    (F₁ F₂ G : (ℤ × ℕ) × (ℤ × ℕ) →₀ K) :
    obTensorMul v (F₁ + F₂) G = obTensorMul v F₁ G + obTensorMul v F₂ G := by
  unfold obTensorMul
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂
    rw [← Finsupp.sum_add]
    apply Finset.sum_congr rfl
    intro q _
    dsimp only
    rw [mul_add, add_mul, Finsupp.single_add]

private lemma obTensorMul_add_right {K : Type} [Field K] (v : K)
    (F G₁ G₂ : (ℤ × ℕ) × (ℤ × ℕ) →₀ K) :
    obTensorMul v F (G₁ + G₂) = obTensorMul v F G₁ + obTensorMul v F G₂ := by
  unfold obTensorMul
  rw [← Finsupp.sum_add]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [Finsupp.sum_add_index']
  · intro q; simp
  · intro q c₁ c₂
    rw [mul_add, Finsupp.single_add]

private lemma obMul_add_left {K : Type} [Field K] (v : K) (f₁ f₂ g : ℤ × ℕ →₀ K) :
    obMul v (f₁ + f₂) g = obMul v f₁ g + obMul v f₂ g := by
  unfold obMul
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂
    rw [← Finsupp.sum_add]
    apply Finset.sum_congr rfl
    intro q _
    dsimp only
    rw [mul_add, add_mul, Finsupp.single_add]

private lemma obMul_add_right {K : Type} [Field K] (v : K) (f g₁ g₂ : ℤ × ℕ →₀ K) :
    obMul v f (g₁ + g₂) = obMul v f g₁ + obMul v f g₂ := by
  unfold obMul
  rw [← Finsupp.sum_add]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [Finsupp.sum_add_index']
  · intro q; simp
  · intro q c₁ c₂
    rw [mul_add, Finsupp.single_add]

private lemma obComul_obMul_single {K : Type} [Field K] {v : K} (hv0 : v ≠ 0)
    (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) (p₁ p₂ : ℤ × ℕ) (c₁ c₂ : K) :
    obComul v (obMul v (Finsupp.single p₁ c₁) (Finsupp.single p₂ c₂)) =
      obTensorMul v (obComul v (Finsupp.single p₁ c₁)) (obComul v (Finsupp.single p₂ c₂)) := by
  rcases p₁ with ⟨s₁, n₁⟩
  rcases p₂ with ⟨s₂, n₂⟩
  have hmul : obMul v (Finsupp.single (s₁, n₁) c₁) (Finsupp.single (s₂, n₂) c₂) =
      Finsupp.single (s₁ + s₂, n₁ + n₂) (v ^ (-((n₁ : ℤ) * s₂)) * c₁ * c₂) := by
    unfold obMul
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  rw [hmul]
  have hlhs :
      obComul v (Finsupp.single (s₁ + s₂, n₁ + n₂) (v ^ (-((n₁ : ℤ) * s₂)) * c₁ * c₂)) =
      ∑ k ∈ Finset.range (n₁ + n₂ + 1),
        Finsupp.single ((s₁ + s₂ + (k : ℤ), n₁ + n₂ - k), (s₁ + s₂ - ((n₁ + n₂ - k : ℕ) : ℤ), k))
          (qBinom (v ^ 2) (n₁ + n₂) k * v ^ (-((k : ℤ) * ((n₁ + n₂ - k : ℕ) : ℤ))) *
            (v ^ (-((n₁ : ℤ) * s₂)) * c₁ * c₂)) := by
    unfold obComul
    rw [Finsupp.sum_single_index (by simp)]
  have hc1 : obComul v (Finsupp.single (s₁, n₁) c₁) =
      ∑ k₁ ∈ Finset.range (n₁ + 1),
        Finsupp.single ((s₁ + (k₁ : ℤ), n₁ - k₁), (s₁ - ((n₁ - k₁ : ℕ) : ℤ), k₁))
          (qBinom (v ^ 2) n₁ k₁ * v ^ (-((k₁ : ℤ) * ((n₁ - k₁ : ℕ) : ℤ))) * c₁) := by
    unfold obComul
    rw [Finsupp.sum_single_index (by simp)]
  have hc2 : obComul v (Finsupp.single (s₂, n₂) c₂) =
      ∑ k₂ ∈ Finset.range (n₂ + 1),
        Finsupp.single ((s₂ + (k₂ : ℤ), n₂ - k₂), (s₂ - ((n₂ - k₂ : ℕ) : ℤ), k₂))
          (qBinom (v ^ 2) n₂ k₂ * v ^ (-((k₂ : ℤ) * ((n₂ - k₂ : ℕ) : ℤ))) * c₂) := by
    unfold obComul
    rw [Finsupp.sum_single_index (by simp)]
  rw [hlhs, hc1, hc2]
  -- Expand obTensorMul over the two finite sums
  have htmul_sum_left : ∀ (S : Finset ℕ) (F : ℕ → (ℤ × ℕ) × (ℤ × ℕ) →₀ K) (G : (ℤ × ℕ) × (ℤ × ℕ) →₀ K),
      obTensorMul v (∑ i ∈ S, F i) G = ∑ i ∈ S, obTensorMul v (F i) G := by
    intro S F G
    classical
    induction S using Finset.induction_on with
    | empty => simp [obTensorMul]
    | @insert a S ha ih =>
        rw [Finset.sum_insert ha, obTensorMul_add_left, ih, Finset.sum_insert ha]
  have htmul_sum_right : ∀ (S : Finset ℕ) (F : (ℤ × ℕ) × (ℤ × ℕ) →₀ K) (G : ℕ → (ℤ × ℕ) × (ℤ × ℕ) →₀ K),
      obTensorMul v F (∑ i ∈ S, G i) = ∑ i ∈ S, obTensorMul v F (G i) := by
    intro S F G
    classical
    induction S using Finset.induction_on with
    | empty => simp [obTensorMul]
    | @insert a S ha ih =>
        rw [Finset.sum_insert ha, obTensorMul_add_right, ih, Finset.sum_insert ha]
  rw [htmul_sum_left]
  simp_rw [htmul_sum_right]
  ext ⟨⟨a₁, m₁⟩, ⟨a₂, m₂⟩⟩
  simp only [Finsupp.finset_sum_apply, obTensorMul, Finsupp.sum_single_index, mul_zero, zero_mul,
    Finsupp.single_zero, Finsupp.single_apply]
  by_cases hm : m₂ ≤ n₁ + n₂ ∧ a₁ = s₁ + s₂ + (m₂ : ℤ) ∧ m₁ = n₁ + n₂ - m₂ ∧ a₂ = s₁ + s₂ - ((n₁ + n₂ - m₂ : ℕ) : ℤ)
  · rcases hm with ⟨hm2, rfl, rfl, rfl⟩
    rw [Finset.sum_eq_single m₂]
    · simp only [↓reduceIte]
      rw [add_comm n₁ n₂, qBinom_vandermonde hv n₂ n₁ m₂]
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k₁ hk₁
      have hk1_le : k₁ ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
      by_cases hk1m : k₁ ≤ m₂
      · simp only [hk1m, ↓reduceIte]
        by_cases hk2_le : m₂ - k₁ ≤ n₂
        · rw [Finset.sum_eq_single (m₂ - k₁)]
          · have heq_pair :
                ((s₁ + ↑k₁ + (s₂ + ↑(m₂ - k₁)), n₁ - k₁ + (n₂ - (m₂ - k₁))),
                 (s₁ - ↑(n₁ - k₁) + (s₂ - ↑(n₂ - (m₂ - k₁))), k₁ + (m₂ - k₁))) =
                ((s₁ + s₂ + ↑m₂, n₂ + n₁ - m₂), (s₁ + s₂ - ↑(n₂ + n₁ - m₂), m₂)) := by
              ext <;> dsimp <;> omega
            rw [if_pos heq_pair]
            have hpow_eq :
                (v ^ 2) ^ (k₁ * (n₂ - (m₂ - k₁))) *
                  v ^ (-((m₂ : ℤ) * ((n₂ + n₁ - m₂ : ℕ) : ℤ))) * v ^ (-((n₁ : ℤ) * s₂)) =
                v ^ (-(((n₁ - k₁ : ℕ) : ℤ) * (s₂ + ((m₂ - k₁ : ℕ) : ℤ))) -
                    (k₁ : ℤ) * (s₂ - ((n₂ - (m₂ - k₁) : ℕ) : ℤ))) *
                  v ^ (-((k₁ : ℤ) * ((n₁ - k₁ : ℕ) : ℤ))) *
                  v ^ (-(((m₂ - k₁ : ℕ) : ℤ) * ((n₂ - (m₂ - k₁) : ℕ) : ℤ))) := by
              rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hv0, ← zpow_add₀ hv0,
                ← zpow_add₀ hv0, ← zpow_add₀ hv0]
              congr 1
              have hcast1 : ((m₂ - k₁ : ℕ) : ℤ) = (m₂ : ℤ) - (k₁ : ℤ) := Nat.cast_sub hk1m
              have hcast2 : ((n₂ - (m₂ - k₁) : ℕ) : ℤ) = (n₂ : ℤ) - ((m₂ - k₁ : ℕ) : ℤ) := Nat.cast_sub hk2_le
              have hcast3 : ((n₁ - k₁ : ℕ) : ℤ) = (n₁ : ℤ) - (k₁ : ℤ) := Nat.cast_sub hk1_le
              have hcast4 : ((n₂ + n₁ - m₂ : ℕ) : ℤ) = (n₂ : ℤ) + (n₁ : ℤ) - (m₂ : ℤ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_add]
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hcast4, hcast3, hcast2, hcast1]
              ring
            calc
              (v ^ 2) ^ (k₁ * (n₂ - (m₂ - k₁))) * qBinom (v ^ 2) n₂ (m₂ - k₁) * qBinom (v ^ 2) n₁ k₁ *
                  v ^ (-((m₂ : ℤ) * ((n₂ + n₁ - m₂ : ℕ) : ℤ))) * (v ^ (-((n₁ : ℤ) * s₂)) * c₁ * c₂)
                  = ((v ^ 2) ^ (k₁ * (n₂ - (m₂ - k₁))) * v ^ (-((m₂ : ℤ) * ((n₂ + n₁ - m₂ : ℕ) : ℤ))) *
                      v ^ (-((n₁ : ℤ) * s₂))) * (qBinom (v ^ 2) n₁ k₁ * qBinom (v ^ 2) n₂ (m₂ - k₁) * c₁ * c₂) := by ring
              _ = (v ^ (-(((n₁ - k₁ : ℕ) : ℤ) * (s₂ + ((m₂ - k₁ : ℕ) : ℤ))) -
                      (k₁ : ℤ) * (s₂ - ((n₂ - (m₂ - k₁) : ℕ) : ℤ))) *
                    v ^ (-((k₁ : ℤ) * ((n₁ - k₁ : ℕ) : ℤ))) *
                    v ^ (-(((m₂ - k₁ : ℕ) : ℤ) * ((n₂ - (m₂ - k₁) : ℕ) : ℤ)))) *
                    (qBinom (v ^ 2) n₁ k₁ * qBinom (v ^ 2) n₂ (m₂ - k₁) * c₁ * c₂) := by rw [hpow_eq]
              _ = v ^ (-(((n₁ - k₁ : ℕ) : ℤ) * (s₂ + ((m₂ - k₁ : ℕ) : ℤ))) -
                      (k₁ : ℤ) * (s₂ - ((n₂ - (m₂ - k₁) : ℕ) : ℤ))) *
                    (qBinom (v ^ 2) n₁ k₁ * v ^ (-((k₁ : ℤ) * ((n₁ - k₁ : ℕ) : ℤ))) * c₁) *
                    (qBinom (v ^ 2) n₂ (m₂ - k₁) * v ^ (-(((m₂ - k₁ : ℕ) : ℤ) * ((n₂ - (m₂ - k₁) : ℕ) : ℤ))) * c₂) := by ring
          · intro k₂ _ hk2ne
            rw [if_neg]
            intro heq
            have h22 : k₁ + k₂ = m₂ := congrArg (fun p => p.2.2) heq
            exact hk2ne (by omega)
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk2_le)) hnot
        · rw [qBinom_eq_zero_of_lt (v ^ 2) n₂ (m₂ - k₁) (by omega)]
          simp only [mul_zero, zero_mul]
          symm
          apply Finset.sum_eq_zero
          intro k₂ hk2
          have hk2' : k₂ ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk2)
          rw [if_neg]
          intro heq
          have h22 : k₁ + k₂ = m₂ := congrArg (fun p => p.2.2) heq
          omega
      · simp only [hk1m, ↓reduceIte, zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro k₂ _
        rw [if_neg]
        intro heq
        have h22 : k₁ + k₂ = m₂ := congrArg (fun p => p.2.2) heq
        omega
    · intro k _ hkm
      rw [if_neg]
      intro heq
      exact hkm (congrArg (fun p => p.2.2) heq)
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm2)) hnot
  · have hl0 :
        (∑ x ∈ Finset.range (n₁ + n₂ + 1),
          if ((s₁ + s₂ + ↑x, n₁ + n₂ - x), (s₁ + s₂ - ↑(n₁ + n₂ - x), x)) = ((a₁, m₁), (a₂, m₂)) then
            qBinom (v ^ 2) (n₁ + n₂) x * v ^ (-((x : ℤ) * ↑(n₁ + n₂ - x))) * (v ^ (-((n₁ : ℤ) * s₂)) * c₁ * c₂)
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [if_neg]
      intro heq
      have h11 : s₁ + s₂ + (k : ℤ) = a₁ := congrArg (fun p => p.1.1) heq
      have h12 : n₁ + n₂ - k = m₁ := congrArg (fun p => p.1.2) heq
      have h21 : s₁ + s₂ - ((n₁ + n₂ - k : ℕ) : ℤ) = a₂ := congrArg (fun p => p.2.1) heq
      have h22 : k = m₂ := congrArg (fun p => p.2.2) heq
      subst h22
      exact hm ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), h11.symm, h12.symm, h21.symm⟩
    have hr0 :
        (∑ x ∈ Finset.range (n₁ + 1), ∑ x_1 ∈ Finset.range (n₂ + 1),
          if ((s₁ + ↑x + (s₂ + ↑x_1), n₁ - x + (n₂ - x_1)),
              (s₁ - ↑(n₁ - x) + (s₂ - ↑(n₂ - x_1)), x + x_1)) = ((a₁, m₁), (a₂, m₂)) then
            v ^ (-(((n₁ - x : ℕ) : ℤ) * (s₂ + (x_1 : ℤ))) - (x : ℤ) * (s₂ - ((n₂ - x_1 : ℕ) : ℤ))) *
              (qBinom (v ^ 2) n₁ x * v ^ (-((x : ℤ) * ((n₁ - x : ℕ) : ℤ))) * c₁) *
              (qBinom (v ^ 2) n₂ x_1 * v ^ (-((x_1 : ℤ) * ((n₂ - x_1 : ℕ) : ℤ))) * c₂)
          else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k₁ hk₁
      apply Finset.sum_eq_zero; intro k₂ hk₂
      rw [if_neg]
      intro heq
      have hk1' : k₁ ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
      have hk2' : k₂ ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
      have h11 : s₁ + (k₁ : ℤ) + (s₂ + (k₂ : ℤ)) = a₁ := congrArg (fun p => p.1.1) heq
      have h12 : n₁ - k₁ + (n₂ - k₂) = m₁ := congrArg (fun p => p.1.2) heq
      have h21 : s₁ - ((n₁ - k₁ : ℕ) : ℤ) + (s₂ - ((n₂ - k₂ : ℕ) : ℤ)) = a₂ := congrArg (fun p => p.2.1) heq
      have h22 : k₁ + k₂ = m₂ := congrArg (fun p => p.2.2) heq
      exact hm ⟨by omega, by omega, by omega, by omega⟩
    rw [hl0, hr0]

private lemma part2 {K : Type} [Field K] (v : K) (hv0 : v ≠ 0) (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) :
    (∀ x y z : ℤ × ℕ →₀ K, ubMul v (ubMul v x y) z = ubMul v x (ubMul v y z)) ∧
    (∀ x : ℤ × ℕ →₀ K, ubMul v (Finsupp.single (0, 0) 1) x = x ∧ ubMul v x (Finsupp.single (0, 0) 1) = x) ∧
    (ubMul v (Finsupp.single (1, 0) 1) (Finsupp.single (0, 1) 1) =
      (v ^ 2) • ubMul v (Finsupp.single (0, 1) 1) (Finsupp.single (1, 0) 1)) ∧
    (∀ f g h : ℤ × ℕ →₀ K, obMul v (obMul v f g) h = obMul v f (obMul v g h)) ∧
    (∀ f : ℤ × ℕ →₀ K, obMul v (Finsupp.single (0, 0) 1) f = f ∧ obMul v f (Finsupp.single (0, 0) 1) = f) ∧
    (obMul v (Finsupp.single (1, 0) 1) (Finsupp.single (0, 1) 1) =
      v • obMul v (Finsupp.single (0, 1) 1) (Finsupp.single (1, 0) 1)) ∧
    (∀ f g : ℤ × ℕ →₀ K, obComul v (obMul v f g) = obTensorMul v (obComul v f) (obComul v g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    have hub_add_left : ∀ a b c : ℤ × ℕ →₀ K, ubMul v (a + b) c = ubMul v a c + ubMul v b c := by
      intro a b c; unfold ubMul
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun p c₁ c₂ => by
        rw [← Finsupp.sum_add]; apply Finset.sum_congr rfl; intro q _; dsimp only; rw [mul_add, add_mul, Finsupp.single_add])]
    have hub_add_right : ∀ a b c : ℤ × ℕ →₀ K, ubMul v a (b + c) = ubMul v a b + ubMul v a c := by
      intro a b c; unfold ubMul
      rw [← Finsupp.sum_add]; apply Finset.sum_congr rfl; intro p _; dsimp only
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun q c₁ c₂ => by rw [mul_add, Finsupp.single_add])]
    induction x using Finsupp.induction with
    | zero => simp [ubMul]
    | single_add p₁ c₁ x₁ _ _ ihx =>
        rw [hub_add_left, hub_add_left, hub_add_left, ihx]; congr 1; clear ihx
        induction y using Finsupp.induction with
        | zero => simp [ubMul]
        | single_add p₂ c₂ y₁ _ _ ihy =>
            rw [hub_add_right, hub_add_left, hub_add_left, hub_add_right, ihy]; congr 1; clear ihy
            induction z using Finsupp.induction with
            | zero => simp [ubMul]
            | single_add p₃ c₃ z₁ _ _ ihz =>
                rw [hub_add_right, hub_add_right, hub_add_right, ihz]; congr 1; clear ihz
                unfold ubMul
                rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                  Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                  Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                  Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
                have hpair : (p₁.1 + p₂.1 + p₃.1, p₁.2 + p₂.2 + p₃.2) = (p₁.1 + (p₂.1 + p₃.1), p₁.2 + (p₂.2 + p₃.2)) := by
                  ext <;> dsimp <;> omega
                rw [hpair]; congr 1
                calc
                  v ^ (-(2 * p₃.1 * ↑(p₁.2 + p₂.2))) * (v ^ (-(2 * p₂.1 * ↑p₁.2)) * c₁ * c₂) * c₃
                      = (v ^ (-(2 * p₃.1 * ↑(p₁.2 + p₂.2))) * v ^ (-(2 * p₂.1 * ↑p₁.2))) * (c₁ * c₂ * c₃) := by ring
                  _ = (v ^ (-(2 * (p₂.1 + p₃.1) * ↑p₁.2)) * v ^ (-(2 * p₃.1 * ↑p₂.2))) * (c₁ * c₂ * c₃) := by
                        rw [← zpow_add₀ hv0, ← zpow_add₀ hv0]
                        congr 2; push_cast; ring
                  _ = v ^ (-(2 * (p₂.1 + p₃.1) * ↑p₁.2)) * c₁ * (v ^ (-(2 * p₃.1 * ↑p₂.2)) * c₂ * c₃) := by ring
  · intro x
    constructor
    · unfold ubMul
      rw [Finsupp.sum_single_index (by simp)]
      simp only [zero_add, Nat.cast_zero, mul_zero, neg_zero, zpow_zero, one_mul, Prod.mk.eta,
        Finsupp.sum_single]
    · unfold ubMul
      conv_lhs => arg 2; ext p c; rw [Finsupp.sum_single_index (by simp)]
      simp only [add_zero, mul_zero, zero_mul, neg_zero, zpow_zero, one_mul, mul_one, Prod.mk.eta,
        Finsupp.sum_single]
  · unfold ubMul
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [Finsupp.smul_single, smul_eq_mul]
    have hpair : ((1 : ℤ) + 0, (0 : ℕ) + 1) = (0 + 1, 1 + 0) := by decide
    rw [hpair]
    congr 1
    have hpow : v ^ 2 * v ^ (-2 : ℤ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hv0]
      simp
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, neg_zero, zpow_zero]
    exact hpow.symm
  · intro f g h
    induction f using Finsupp.induction with
    | zero => simp [obMul]
    | single_add p₁ c₁ f₁ _ _ ihf =>
        rw [obMul_add_left, obMul_add_left, obMul_add_left, ihf]; congr 1; clear ihf
        induction g using Finsupp.induction with
        | zero => simp [obMul]
        | single_add p₂ c₂ g₁ _ _ ihg =>
            rw [obMul_add_right, obMul_add_left, obMul_add_left, obMul_add_right, ihg]; congr 1; clear ihg
            induction h using Finsupp.induction with
            | zero => simp [obMul]
            | single_add p₃ c₃ h₁ _ _ ihh =>
                rw [obMul_add_right, obMul_add_right, obMul_add_right, ihh]; congr 1; clear ihh
                unfold obMul
                rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                  Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                  Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                  Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
                have hpair : (p₁.1 + p₂.1 + p₃.1, p₁.2 + p₂.2 + p₃.2) = (p₁.1 + (p₂.1 + p₃.1), p₁.2 + (p₂.2 + p₃.2)) := by
                  ext <;> dsimp <;> omega
                rw [hpair]; congr 1
                calc
                  v ^ (-(↑(p₁.2 + p₂.2) * p₃.1)) * (v ^ (-(↑p₁.2 * p₂.1)) * c₁ * c₂) * c₃
                      = (v ^ (-(↑(p₁.2 + p₂.2) * p₃.1)) * v ^ (-(↑p₁.2 * p₂.1))) * (c₁ * c₂ * c₃) := by ring
                  _ = (v ^ (-(↑p₁.2 * (p₂.1 + p₃.1))) * v ^ (-(↑p₂.2 * p₃.1))) * (c₁ * c₂ * c₃) := by
                        rw [← zpow_add₀ hv0, ← zpow_add₀ hv0]
                        congr 2; push_cast; ring
                  _ = v ^ (-(↑p₁.2 * (p₂.1 + p₃.1))) * c₁ * (v ^ (-(↑p₂.2 * p₃.1)) * c₂ * c₃) := by ring
  · intro f
    constructor
    · unfold obMul
      rw [Finsupp.sum_single_index (by simp)]
      simp only [zero_add, Nat.cast_zero, zero_mul, neg_zero, zpow_zero, one_mul, Prod.mk.eta,
        Finsupp.sum_single]
    · unfold obMul
      conv_lhs => arg 2; ext p c; rw [Finsupp.sum_single_index (by simp)]
      simp only [add_zero, mul_zero, neg_zero, zpow_zero, one_mul, mul_one, Prod.mk.eta,
        Finsupp.sum_single]
  · unfold obMul
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [Finsupp.smul_single, smul_eq_mul]
    have hpair : ((1 : ℤ) + 0, (0 : ℕ) + 1) = (0 + 1, 1 + 0) := by decide
    rw [hpair]
    congr 1
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, mul_one, neg_zero, zpow_zero,
      one_mul, zpow_neg_one]
    exact (mul_inv_cancel₀ hv0).symm
  · intro f g
    induction f using Finsupp.induction with
    | zero => simp [obMul, obComul, obTensorMul]
    | single_add p₁ c₁ f₁ _ _ ihf =>
        rw [obMul_add_left, obComul_add, obComul_add, obTensorMul_add_left, ihf]
        congr 1
        clear ihf
        induction g using Finsupp.induction with
        | zero => simp [obMul, obComul, obTensorMul]
        | single_add p₂ c₂ g₂ _ _ ihg =>
            rw [obMul_add_right, obComul_add, obComul_add, obTensorMul_add_right, ihg]
            congr 1
            exact obComul_obMul_single hv0 hv p₁ p₂ c₁ c₂

private lemma tri_add (a b : ℕ) :
    ((a + b) * (a + b - 1) / 2 : ℕ) = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  have h2 : ∀ n : ℕ, 2 ∣ n * (n - 1) := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by simp only [Nat.add_sub_cancel]; ring⟩
  have hmul : 2 * ((a + b) * (a + b - 1) / 2) =
      2 * (a * (a - 1) / 2 + b * (b - 1) / 2 + a * b) := by
    rw [Nat.mul_div_cancel' (h2 (a + b)), mul_add, mul_add,
      Nat.mul_div_cancel' (h2 a), Nat.mul_div_cancel' (h2 b)]
    cases a <;> cases b <;> simp <;> ring
  omega

private lemma hopfPair_single {K : Type} [Field K] (v : K) (p q : ℤ × ℕ) (cx cf : K) :
    hopfPair v (Finsupp.single p cx) (Finsupp.single q cf) =
      if p.2 = q.2 then
        cx * cf *
          v ^ (p.1 * q.1 + p.1 * (q.2 : ℤ) + q.1 * (q.2 : ℤ) - ((q.2 * (q.2 - 1) / 2 : ℕ) : ℤ)) *
          qFact (v ^ 2) q.2
      else 0 := by
  unfold hopfPair
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

set_option maxHeartbeats 800000 in
private lemma part3 {K : Type} [Field K] (v : K) (hv0 : v ≠ 0) (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) :
    (∀ x f g : ℤ × ℕ →₀ K,
      hopfPair v x (obMul v f g) =
        (ubComul v x).sum fun p c =>
          c * hopfPair v (Finsupp.single p.1 1) f * hopfPair v (Finsupp.single p.2 1) g) ∧
    (∀ x y f : ℤ × ℕ →₀ K,
      hopfPair v (ubMul v x y) f =
        (obComul v f).sum fun p c =>
          c * hopfPair v x (Finsupp.single p.1 1) * hopfPair v y (Finsupp.single p.2 1)) ∧
    (∀ m n : ℕ,
      hopfPair v (Finsupp.single (0, m) 1) (Finsupp.single (0, n) 1) =
        if m = n then v ^ (-((n * (n - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x f g
    unfold hopfPair obMul ubComul
    simp only [Finsupp.sum_sum_index, Finsupp.sum_single_index, mul_zero, zero_mul,
      ite_self, add_mul, mul_add, ite_add_zero, implies_true]
    -- Reduce by expanding sums over supports
    have hsum_single : ∀ (S : Finset ℕ) (F : ℕ → (ℤ × ℕ) × (ℤ × ℕ) →₀ K)
        (h : (ℤ × ℕ) × (ℤ × ℕ) → K → K),
        (∀ p, h p 0 = 0) → (∀ p a b, h p (a + b) = h p a + h p b) →
        (∑ j ∈ S, F j).sum h = ∑ j ∈ S, (F j).sum h := by
      intro S F h h0 hadd
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finsupp.sum_add_index' h0 hadd, ih, Finset.sum_insert ha]
    have h1 : ∀ (p : ℤ × ℕ) (cx : K),
        (∑ j ∈ Finset.range (p.2 + 1),
          Finsupp.single ((p.1 + (j : ℤ), p.2 - j), (p.1, j))
            (qBinom (v ^ 2) p.2 j * v ^ (-(2 * (j : ℤ) * ((p.2 - j : ℕ) : ℤ))) * cx)).sum
          (fun pq c =>
            c * (f.sum fun q cf => if pq.1.2 = q.2 then
              1 * cf * v ^ (pq.1.1 * q.1 + pq.1.1 * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) *
                qFact (v ^ 2) q.2 else 0) *
            (g.sum fun q cf => if pq.2.2 = q.2 then
              1 * cf * v ^ (pq.2.1 * q.1 + pq.2.1 * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) *
                qFact (v ^ 2) q.2 else 0)) =
        f.sum fun q₁ cf₁ => g.sum fun q₂ cf₂ =>
          if p.2 = q₁.2 + q₂.2 then
            cx * (v ^ (-((q₁.2 : ℤ) * q₂.1)) * cf₁ * cf₂) *
              v ^ (p.1 * (q₁.1 + q₂.1) + p.1 * ↑(q₁.2 + q₂.2) + (q₁.1 + q₂.1) * ↑(q₁.2 + q₂.2) -
                ↑((q₁.2 + q₂.2) * (q₁.2 + q₂.2 - 1) / 2)) *
              qFact (v ^ 2) (q₁.2 + q₂.2)
          else 0 := by
      intro ⟨r, m⟩ cx
      rw [hsum_single _ _ _ (by intro _; simp) (by intro _ _ _; ring)]
      simp only [Finsupp.sum_single_index, zero_mul]
      simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ⟨s₁, n₁⟩ _
      apply Finset.sum_congr rfl; intro ⟨s₂, n₂⟩ _
      by_cases hm : m = n₁ + n₂
      · subst hm
        rw [if_pos rfl, Finset.sum_eq_single n₂]
        · simp only [Nat.add_sub_cancel, ↓reduceIte, one_mul]
          have hq := qBinom_mul_qFact (v ^ 2) (n₁ + n₂) n₂ (Nat.le_add_left n₂ n₁)
          rw [Nat.add_sub_cancel] at hq
          have hexp :
              v ^ (-(2 * (n₂ : ℤ) * (n₁ : ℤ))) *
                v ^ ((r + ↑n₂) * s₁ + (r + ↑n₂) * ↑n₁ + s₁ * ↑n₁ - ↑(n₁ * (n₁ - 1) / 2)) *
                v ^ (r * s₂ + r * ↑n₂ + s₂ * ↑n₂ - ↑(n₂ * (n₂ - 1) / 2)) =
              v ^ (-((n₁ : ℤ) * s₂)) *
                v ^ (r * (s₁ + s₂) + r * ↑(n₁ + n₂) + (s₁ + s₂) * ↑(n₁ + n₂) -
                  ↑((n₁ + n₂) * (n₁ + n₂ - 1) / 2)) := by
            rw [← zpow_add₀ hv0, ← zpow_add₀ hv0, ← zpow_add₀ hv0]
            congr 1
            rw [tri_add n₁ n₂]
            push_cast
            ring
          calc
            qBinom (v ^ 2) (n₁ + n₂) n₂ * v ^ (-(2 * (n₂ : ℤ) * (n₁ : ℤ))) * cx *
                (f (s₁, n₁) * v ^ ((r + ↑n₂) * s₁ + (r + ↑n₂) * ↑n₁ + s₁ * ↑n₁ - ↑(n₁ * (n₁ - 1) / 2)) *
                  qFact (v ^ 2) n₁) *
                (g (s₂, n₂) * v ^ (r * s₂ + r * ↑n₂ + s₂ * ↑n₂ - ↑(n₂ * (n₂ - 1) / 2)) *
                  qFact (v ^ 2) n₂)
                = (qBinom (v ^ 2) (n₁ + n₂) n₂ * qFact (v ^ 2) n₂ * qFact (v ^ 2) n₁) *
                    (v ^ (-(2 * (n₂ : ℤ) * (n₁ : ℤ))) *
                      v ^ ((r + ↑n₂) * s₁ + (r + ↑n₂) * ↑n₁ + s₁ * ↑n₁ - ↑(n₁ * (n₁ - 1) / 2)) *
                      v ^ (r * s₂ + r * ↑n₂ + s₂ * ↑n₂ - ↑(n₂ * (n₂ - 1) / 2))) *
                    (cx * f (s₁, n₁) * g (s₂, n₂)) := by ring
            _ = qFact (v ^ 2) (n₁ + n₂) *
                  (v ^ (-((n₁ : ℤ) * s₂)) *
                    v ^ (r * (s₁ + s₂) + r * ↑(n₁ + n₂) + (s₁ + s₂) * ↑(n₁ + n₂) -
                      ↑((n₁ + n₂) * (n₁ + n₂ - 1) / 2))) *
                  (cx * f (s₁, n₁) * g (s₂, n₂)) := by rw [hq, hexp]
            _ = cx * (v ^ (-(↑n₁ * s₂)) * f (s₁, n₁) * g (s₂, n₂)) *
                  v ^ (r * (s₁ + s₂) + r * ↑(n₁ + n₂) + (s₁ + s₂) * ↑(n₁ + n₂) -
                    ↑((n₁ + n₂) * (n₁ + n₂ - 1) / 2)) *
                  qFact (v ^ 2) (n₁ + n₂) := by ring
        · intro j _ hjn
          simp [hjn]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [if_neg hm]
        apply Finset.sum_eq_zero
        intro j hj
        by_cases hjn : j = n₂
        · subst hjn
          have hne : m - j ≠ n₁ := by
            have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            omega
          simp [hne]
        · simp [hjn]
    apply Finset.sum_congr rfl; intro p _
    dsimp only
    have h1_rhs_p :
        ((∑ j ∈ Finset.range (p.2 + 1),
            Finsupp.single ((p.1 + (j : ℤ), p.2 - j), p.1, j)
              (qBinom (v ^ 2) p.2 j * v ^ (-(2 * (j : ℤ) * ((p.2 - j : ℕ) : ℤ))) * x p)).sum
          fun pq c =>
            c * ((Finsupp.single pq.1 1).sum fun p cx =>
              f.sum fun q cf =>
                if p.2 = q.2 then
                  cx * cf * v ^ (p.1 * q.1 + p.1 * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) * qFact (v ^ 2) q.2
                else 0) *
            ((Finsupp.single pq.2 1).sum fun p cx =>
              g.sum fun q cf =>
                if p.2 = q.2 then
                  cx * cf * v ^ (p.1 * q.1 + p.1 * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) * qFact (v ^ 2) q.2
                else 0)) =
        (∑ j ∈ Finset.range (p.2 + 1),
            Finsupp.single ((p.1 + (j : ℤ), p.2 - j), p.1, j)
              (qBinom (v ^ 2) p.2 j * v ^ (-(2 * (j : ℤ) * ((p.2 - j : ℕ) : ℤ))) * x p)).sum
          fun pq c =>
            c * (f.sum fun q cf => if pq.1.2 = q.2 then
              1 * cf * v ^ (pq.1.1 * q.1 + pq.1.1 * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) *
                qFact (v ^ 2) q.2 else 0) *
            (g.sum fun q cf => if pq.2.2 = q.2 then
              1 * cf * v ^ (pq.2.1 * q.1 + pq.2.1 * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) *
                qFact (v ^ 2) q.2 else 0) := by
      apply Finset.sum_congr rfl; intro pq _
      dsimp only
      rw [Finsupp.sum_single_index (by simp [Finsupp.sum]),
        Finsupp.sum_single_index (by simp [Finsupp.sum])]
    rw [h1_rhs_p, h1 p (x p)]
    apply Finset.sum_congr rfl; intro q₁ _
    apply Finset.sum_congr rfl; intro q₂ _
    dsimp only
    split_ifs <;> congr 2 <;> ring
  · intro x y f
    unfold hopfPair ubMul obComul
    simp only [Finsupp.sum_sum_index, Finsupp.sum_single_index, mul_zero, zero_mul,
      ite_self, add_mul, mul_add, ite_add_zero, implies_true]
    have hsum_single : ∀ (S : Finset ℕ) (F : ℕ → (ℤ × ℕ) × (ℤ × ℕ) →₀ K)
        (h : (ℤ × ℕ) × (ℤ × ℕ) → K → K),
        (∀ p, h p 0 = 0) → (∀ p a b, h p (a + b) = h p a + h p b) →
        (∑ j ∈ S, F j).sum h = ∑ j ∈ S, (F j).sum h := by
      intro S F h h0 hadd
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finsupp.sum_add_index' h0 hadd, ih, Finset.sum_insert ha]
    have h2 : ∀ (q : ℤ × ℕ) (cf : K),
        (∑ k ∈ Finset.range (q.2 + 1),
          Finsupp.single ((q.1 + (k : ℤ), q.2 - k), (q.1 - ((q.2 - k : ℕ) : ℤ), k))
            (qBinom (v ^ 2) q.2 k * v ^ (-((k : ℤ) * ((q.2 - k : ℕ) : ℤ))) * cf)).sum
          (fun pq c =>
            c * (x.sum fun p cx => if p.2 = pq.1.2 then
              cx * 1 * v ^ (p.1 * pq.1.1 + p.1 * ↑pq.1.2 + pq.1.1 * ↑pq.1.2 - ↑(pq.1.2 * (pq.1.2 - 1) / 2)) *
                qFact (v ^ 2) pq.1.2 else 0) *
            (y.sum fun p cy => if p.2 = pq.2.2 then
              cy * 1 * v ^ (p.1 * pq.2.1 + p.1 * ↑pq.2.2 + pq.2.1 * ↑pq.2.2 - ↑(pq.2.2 * (pq.2.2 - 1) / 2)) *
                qFact (v ^ 2) pq.2.2 else 0)) =
        x.sum fun p₁ cx₁ => y.sum fun p₂ cy₂ =>
          if p₁.2 + p₂.2 = q.2 then
            v ^ (-(2 * p₂.1 * ↑p₁.2)) * cx₁ * cy₂ * cf *
              v ^ ((p₁.1 + p₂.1) * q.1 + (p₁.1 + p₂.1) * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) *
              qFact (v ^ 2) q.2
          else 0 := by
      intro ⟨s, n⟩ cf
      rw [hsum_single _ _ _ (by intro _; simp) (by intro _ _ _; ring)]
      simp only [Finsupp.sum_single_index, zero_mul]
      simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ⟨r₁, m₁⟩ _
      apply Finset.sum_congr rfl; intro ⟨r₂, m₂⟩ _
      by_cases hn : m₁ + m₂ = n
      · subst hn
        rw [if_pos rfl, Finset.sum_eq_single m₂]
        · simp only [Nat.add_sub_cancel, ↓reduceIte, mul_one]
          have hq := qBinom_mul_qFact (v ^ 2) (m₁ + m₂) m₂ (Nat.le_add_left m₂ m₁)
          rw [Nat.add_sub_cancel] at hq
          have hexp :
              v ^ (-((m₂ : ℤ) * (m₁ : ℤ))) *
                v ^ (r₁ * (s + ↑m₂) + r₁ * ↑m₁ + (s + ↑m₂) * ↑m₁ - ↑(m₁ * (m₁ - 1) / 2)) *
                v ^ (r₂ * (s - ↑m₁) + r₂ * ↑m₂ + (s - ↑m₁) * ↑m₂ - ↑(m₂ * (m₂ - 1) / 2)) =
              v ^ (-(2 * r₂ * ↑m₁)) *
                v ^ ((r₁ + r₂) * s + (r₁ + r₂) * ↑(m₁ + m₂) + s * ↑(m₁ + m₂) -
                  ↑((m₁ + m₂) * (m₁ + m₂ - 1) / 2)) := by
            rw [← zpow_add₀ hv0, ← zpow_add₀ hv0, ← zpow_add₀ hv0]
            congr 1
            rw [tri_add m₁ m₂]
            push_cast
            ring
          calc
            qBinom (v ^ 2) (m₁ + m₂) m₂ * v ^ (-((m₂ : ℤ) * (m₁ : ℤ))) * cf *
                (x (r₁, m₁) * v ^ (r₁ * (s + ↑m₂) + r₁ * ↑m₁ + (s + ↑m₂) * ↑m₁ - ↑(m₁ * (m₁ - 1) / 2)) *
                  qFact (v ^ 2) m₁) *
                (y (r₂, m₂) * v ^ (r₂ * (s - ↑m₁) + r₂ * ↑m₂ + (s - ↑m₁) * ↑m₂ - ↑(m₂ * (m₂ - 1) / 2)) *
                  qFact (v ^ 2) m₂)
                = (qBinom (v ^ 2) (m₁ + m₂) m₂ * qFact (v ^ 2) m₂ * qFact (v ^ 2) m₁) *
                    (v ^ (-((m₂ : ℤ) * (m₁ : ℤ))) *
                      v ^ (r₁ * (s + ↑m₂) + r₁ * ↑m₁ + (s + ↑m₂) * ↑m₁ - ↑(m₁ * (m₁ - 1) / 2)) *
                      v ^ (r₂ * (s - ↑m₁) + r₂ * ↑m₂ + (s - ↑m₁) * ↑m₂ - ↑(m₂ * (m₂ - 1) / 2))) *
                    (x (r₁, m₁) * y (r₂, m₂) * cf) := by ring
            _ = qFact (v ^ 2) (m₁ + m₂) *
                  (v ^ (-(2 * r₂ * ↑m₁)) *
                    v ^ ((r₁ + r₂) * s + (r₁ + r₂) * ↑(m₁ + m₂) + s * ↑(m₁ + m₂) -
                      ↑((m₁ + m₂) * (m₁ + m₂ - 1) / 2))) *
                  (x (r₁, m₁) * y (r₂, m₂) * cf) := by rw [hq, hexp]
            _ = v ^ (-(2 * r₂ * ↑m₁)) * x (r₁, m₁) * y (r₂, m₂) * cf *
                  v ^ ((r₁ + r₂) * s + (r₁ + r₂) * ↑(m₁ + m₂) + s * ↑(m₁ + m₂) -
                    ↑((m₁ + m₂) * (m₁ + m₂ - 1) / 2)) *
                  qFact (v ^ 2) (m₁ + m₂) := by ring
        · intro k _ hkm
          have hne : m₂ ≠ k := Ne.symm hkm
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [if_neg hn]
        apply Finset.sum_eq_zero
        intro k hk
        by_cases hkm : m₂ = k
        · subst hkm
          have hne : m₁ ≠ n - m₂ := by
            have hkle : m₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            omega
          simp [hne]
        · simp [hkm]
    have hadd_f : ∀ (a : ℤ × ℕ) (b₁ b₂ : K),
        (f.sum fun q cf =>
          if a.2 = q.2 then
            (b₁ + b₂) * cf * v ^ (a.1 * q.1 + a.1 * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) * qFact (v ^ 2) q.2
          else 0) =
        (f.sum fun q cf =>
          if a.2 = q.2 then
            b₁ * cf * v ^ (a.1 * q.1 + a.1 * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) * qFact (v ^ 2) q.2
          else 0) +
        (f.sum fun q cf =>
          if a.2 = q.2 then
            b₂ * cf * v ^ (a.1 * q.1 + a.1 * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) * qFact (v ^ 2) q.2
          else 0) := by
      intro a b₁ b₂
      simp only [Finsupp.sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro q _
      split_ifs <;> ring
    rw [Finsupp.sum_sum_index (by intro _; simp) hadd_f]
    have hlhs_simp :
        (x.sum fun p₁ cx₁ =>
          (y.sum fun p₂ cy₂ =>
            Finsupp.single (p₁.1 + p₂.1, p₁.2 + p₂.2) (v ^ (-(2 * p₂.1 * ↑p₁.2)) * cx₁ * cy₂)).sum fun p cx =>
            f.sum fun q cf =>
              if p.2 = q.2 then
                cx * cf * v ^ (p.1 * q.1 + p.1 * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) * qFact (v ^ 2) q.2
              else 0) =
        x.sum fun p₁ cx₁ => y.sum fun p₂ cy₂ => f.sum fun q cf =>
          if p₁.2 + p₂.2 = q.2 then
            v ^ (-(2 * p₂.1 * ↑p₁.2)) * cx₁ * cy₂ * cf *
              v ^ ((p₁.1 + p₂.1) * q.1 + (p₁.1 + p₂.1) * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) *
              qFact (v ^ 2) q.2
          else 0 := by
      apply Finset.sum_congr rfl; intro p₁ _
      dsimp only
      rw [Finsupp.sum_sum_index (by intro _; simp [Finsupp.sum]) hadd_f]
      apply Finset.sum_congr rfl; intro p₂ _
      dsimp only
      rw [Finsupp.sum_single_index (by simp [Finsupp.sum])]
    rw [hlhs_simp]
    simp only [Finsupp.sum]
    calc
      (∑ p₁ ∈ x.support, ∑ p₂ ∈ y.support, ∑ q ∈ f.support,
        if p₁.2 + p₂.2 = q.2 then
          v ^ (-(2 * p₂.1 * ↑p₁.2)) * x p₁ * y p₂ * f q *
            v ^ ((p₁.1 + p₂.1) * q.1 + (p₁.1 + p₂.1) * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) *
            qFact (v ^ 2) q.2
        else 0)
          = ∑ q ∈ f.support, ∑ p₁ ∈ x.support, ∑ p₂ ∈ y.support,
              if p₁.2 + p₂.2 = q.2 then
                v ^ (-(2 * p₂.1 * ↑p₁.2)) * x p₁ * y p₂ * f q *
                  v ^ ((p₁.1 + p₂.1) * q.1 + (p₁.1 + p₂.1) * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) *
                  qFact (v ^ 2) q.2
              else 0 := by
            conv_lhs => arg 2; ext p₁; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = _ := by
            apply Finset.sum_congr rfl; intro q _
            exact (h2 q (f q)).symm
  · intro m n
    rw [hopfPair_single]
    simp

private lemma vandermonde_zero {K : Type} [Field K] {v : K} (hv0 : v ≠ 0)
    (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) (S : Finset ℤ) (c : ℤ → K)
    (h : ∀ s : ℕ, ∑ r ∈ S, c r * (v ^ r) ^ s = 0) :
    ∀ r ∈ S, c r = 0 := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => intro r hr; exact absurd hr (Finset.notMem_empty r)
  | @insert r₀ T hr₀ ih =>
      have hT : ∀ r ∈ T, c r * (v ^ r - v ^ r₀) = 0 := by
        apply ih (fun r => c r * (v ^ r - v ^ r₀))
        intro s
        have h1 := h (s + 1)
        have h0 := h s
        rw [Finset.sum_insert hr₀] at h1 h0
        have hdiff :
            (c r₀ * (v ^ r₀) ^ (s + 1) + ∑ r ∈ T, c r * (v ^ r) ^ (s + 1)) -
              v ^ r₀ * (c r₀ * (v ^ r₀) ^ s + ∑ r ∈ T, c r * (v ^ r) ^ s) = 0 := by
          rw [h1, h0, mul_zero, sub_self]
        rw [mul_add, Finset.mul_sum] at hdiff
        have hcancel : c r₀ * (v ^ r₀) ^ (s + 1) - v ^ r₀ * (c r₀ * (v ^ r₀) ^ s) = 0 := by
          rw [pow_succ]; ring
        have hsum :
            (∑ r ∈ T, c r * (v ^ r) ^ (s + 1)) - (∑ r ∈ T, v ^ r₀ * (c r * (v ^ r) ^ s)) =
              ∑ r ∈ T, c r * (v ^ r - v ^ r₀) * (v ^ r) ^ s := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro r _
          rw [pow_succ]; ring
        have htot : ∑ r ∈ T, c r * (v ^ r - v ^ r₀) * (v ^ r) ^ s = 0 := by
          rw [← hsum]
          calc
            (∑ r ∈ T, c r * (v ^ r) ^ (s + 1)) - ∑ r ∈ T, v ^ r₀ * (c r * (v ^ r) ^ s)
                = (c r₀ * (v ^ r₀) ^ (s + 1) + ∑ r ∈ T, c r * (v ^ r) ^ (s + 1)) -
                    (v ^ r₀ * (c r₀ * (v ^ r₀) ^ s) + ∑ r ∈ T, v ^ r₀ * (c r * (v ^ r) ^ s)) := by
                  rw [show c r₀ * (v ^ r₀) ^ (s + 1) = v ^ r₀ * (c r₀ * (v ^ r₀) ^ s) from sub_eq_zero.mp hcancel]
                  ring
            _ = 0 := hdiff
        exact htot
      have hcT : ∀ r ∈ T, c r = 0 := by
        intro r hr
        have hmul := hT r hr
        have hne : v ^ r - v ^ r₀ ≠ 0 := by
          intro heq
          have hpow : v ^ r = v ^ r₀ := sub_eq_zero.mp heq
          have hrne : r ≠ r₀ := fun h => hr₀ (h ▸ hr)
          have h1 : v ^ (r - r₀) = 1 := by
            rw [zpow_sub₀ hv0, hpow, div_self (zpow_ne_zero r₀ hv0)]
          rcases lt_or_gt_of_ne hrne with hlt | hgt
          · have hpos : 0 < r₀ - r := sub_pos.mpr hlt
            have hnat : v ^ (r₀ - r).toNat = 1 := by
              rw [← zpow_natCast, Int.toNat_of_nonneg (le_of_lt hpos), zpow_sub₀ hv0, hpow,
                div_self (zpow_ne_zero r₀ hv0)]
            exact hv (r₀ - r).toNat (by omega) hnat
          · have hpos : 0 < r - r₀ := sub_pos.mpr hgt
            have hnat : v ^ (r - r₀).toNat = 1 := by
              rw [← zpow_natCast, Int.toNat_of_nonneg (le_of_lt hpos)]
              exact h1
            exact hv (r - r₀).toNat (by omega) hnat
        exact (mul_eq_zero.mp hmul).resolve_right hne
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrT
      · have h0 := h 0
        rw [Finset.sum_insert hr₀, Finset.sum_eq_zero (fun r hr => by rw [hcT r hr, zero_mul])] at h0
        simpa using h0
      · exact hcT r hrT

set_option maxHeartbeats 800000 in
private lemma part4 {K : Type} [Field K] (v : K) (hv0 : v ≠ 0) (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) :
    (∀ x : ℤ × ℕ →₀ K, (∀ f : ℤ × ℕ →₀ K, hopfPair v x f = 0) → x = 0) ∧
    (∀ f : ℤ × ℕ →₀ K, (∀ x : ℤ × ℕ →₀ K, hopfPair v x f = 0) → f = 0) := by
  classical
  constructor
  · intro x hx
    ext ⟨r, n⟩
    change x (r, n) = 0
    let S : Finset ℤ := (x.support.filter (fun p => p.2 = n)).image Prod.fst
    by_cases hr : r ∈ S
    · have hvan : ∀ s : ℕ, ∑ r' ∈ S, (x (r', n) * v ^ (r' * (n : ℤ))) * (v ^ r') ^ s = 0 := by
        intro s
        have h0 := hx (Finsupp.single ((s : ℤ), n) 1)
        unfold hopfPair at h0
        have h0' :
            x.sum (fun p cx =>
              if p.2 = n then
                cx * v ^ (p.1 * ↑s + p.1 * ↑n + ↑s * ↑n - ↑(n * (n - 1) / 2)) * qFact (v ^ 2) n
              else 0) = 0 := by
          refine Eq.trans ?_ h0
          apply Finset.sum_congr rfl; intro p _
          dsimp only
          rw [Finsupp.sum_single_index (by simp)]
          simp only [mul_one]
        have hsum_eq :
            x.sum (fun p cx =>
              if p.2 = n then
                cx * v ^ (p.1 * ↑s + p.1 * ↑n + ↑s * ↑n - ↑(n * (n - 1) / 2)) * qFact (v ^ 2) n
              else 0) =
            (v ^ ((s : ℤ) * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n) *
              ∑ r' ∈ S, (x (r', n) * v ^ (r' * (n : ℤ))) * (v ^ r') ^ s := by
          rw [Finset.mul_sum, Finsupp.sum]
          have hsub : ∀ p ∈ x.support,
              (if p.2 = n then
                x p * v ^ (p.1 * ↑s + p.1 * ↑n + ↑s * ↑n - ↑(n * (n - 1) / 2)) * qFact (v ^ 2) n
              else 0) =
              if p.2 = n then
                (v ^ ((s : ℤ) * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n) *
                  ((x p * v ^ (p.1 * (n : ℤ))) * (v ^ p.1) ^ s)
              else 0 := by
            intro p _
            split_ifs
            · rw [← zpow_natCast (v ^ p.1), ← zpow_mul]
              have hexp : v ^ (p.1 * ↑s + p.1 * ↑n + ↑s * ↑n - ↑(n * (n - 1) / 2)) =
                  v ^ ((s : ℤ) * (n : ℤ) - ↑(n * (n - 1) / 2)) * v ^ (p.1 * ↑n) * v ^ (p.1 * ↑s) := by
                rw [← zpow_add₀ hv0, ← zpow_add₀ hv0]
                congr 1; ring
              rw [hexp]; ring
            · rfl
          rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
          apply Finset.sum_nbij' (fun p => p.1) (fun r' => (r', n))
          · intro p hp
            exact Finset.mem_image_of_mem Prod.fst hp
          · intro r' hr'
            rcases Finset.mem_image.mp hr' with ⟨⟨r'', n''⟩, hp, rfl⟩
            have hn'' : n'' = n := (Finset.mem_filter.mp hp).2
            subst hn''
            exact hp
          · intro p hp; ext; rfl; exact (Finset.mem_filter.mp hp).2.symm
          · intro r' _; rfl
          · intro p hp
            have hpn : p.2 = n := (Finset.mem_filter.mp hp).2
            have hp_eq : p = (p.1, n) := Prod.ext rfl hpn
            conv_lhs => rw [hp_eq]
        rw [hsum_eq] at h0'
        have hne : v ^ ((s : ℤ) * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n ≠ 0 :=
          mul_ne_zero (zpow_ne_zero _ hv0) (qFact_ne_zero hv n)
        exact (mul_eq_zero.mp h0').resolve_left hne
      have hcr := vandermonde_zero hv0 hv S (fun r' => x (r', n) * v ^ (r' * (n : ℤ))) hvan r hr
      exact (mul_eq_zero.mp hcr).resolve_right (zpow_ne_zero _ hv0)
    · by_contra hne
      exact hr (Finset.mem_image.mpr ⟨(r, n), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, rfl⟩, rfl⟩)
  · intro f hf
    ext ⟨s, n⟩
    change f (s, n) = 0
    let S : Finset ℤ := (f.support.filter (fun q => q.2 = n)).image Prod.fst
    by_cases hs : s ∈ S
    · have hvan : ∀ r : ℕ, ∑ s' ∈ S, (f (s', n) * v ^ (s' * (n : ℤ))) * (v ^ s') ^ r = 0 := by
        intro r
        have h0 := hf (Finsupp.single ((r : ℤ), n) 1)
        unfold hopfPair at h0
        rw [Finsupp.sum_single_index (by simp)] at h0
        simp only [one_mul] at h0
        have hsum_eq :
            f.sum (fun q cf =>
              if n = q.2 then
                cf * v ^ (↑r * q.1 + ↑r * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) * qFact (v ^ 2) q.2
              else 0) =
            (v ^ ((r : ℤ) * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n) *
              ∑ s' ∈ S, (f (s', n) * v ^ (s' * (n : ℤ))) * (v ^ s') ^ r := by
          rw [Finset.mul_sum, Finsupp.sum]
          have hsub : ∀ q ∈ f.support,
              (if n = q.2 then
                f q * v ^ (↑r * q.1 + ↑r * ↑q.2 + q.1 * ↑q.2 - ↑(q.2 * (q.2 - 1) / 2)) * qFact (v ^ 2) q.2
              else 0) =
              if q.2 = n then
                (v ^ ((r : ℤ) * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n) *
                  ((f q * v ^ (q.1 * (n : ℤ))) * (v ^ q.1) ^ r)
              else 0 := by
            intro q _
            by_cases hqn : q.2 = n
            · rw [if_pos hqn.symm, if_pos hqn, hqn, ← zpow_natCast (v ^ q.1), ← zpow_mul]
              have hexp : v ^ (↑r * q.1 + ↑r * ↑n + q.1 * ↑n - ↑(n * (n - 1) / 2)) =
                  v ^ ((r : ℤ) * (n : ℤ) - ↑(n * (n - 1) / 2)) * v ^ (q.1 * ↑n) * v ^ (q.1 * ↑r) := by
                rw [← zpow_add₀ hv0, ← zpow_add₀ hv0]
                congr 1; ring
              rw [hexp]; ring
            · rw [if_neg (Ne.symm hqn), if_neg hqn]
          rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
          apply Finset.sum_nbij' (fun q => q.1) (fun s' => (s', n))
          · intro q hq
            exact Finset.mem_image_of_mem Prod.fst hq
          · intro s' hs'
            rcases Finset.mem_image.mp hs' with ⟨⟨s'', n''⟩, hq, rfl⟩
            have hn'' : n'' = n := (Finset.mem_filter.mp hq).2
            subst hn''
            exact hq
          · intro q hq; ext; rfl; exact (Finset.mem_filter.mp hq).2.symm
          · intro s' _; rfl
          · intro q hq
            have hqn : q.2 = n := (Finset.mem_filter.mp hq).2
            have hq_eq : q = (q.1, n) := Prod.ext rfl hqn
            conv_lhs => rw [hq_eq]
        rw [hsum_eq] at h0
        have hne : v ^ ((r : ℤ) * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n ≠ 0 :=
          mul_ne_zero (zpow_ne_zero _ hv0) (qFact_ne_zero hv n)
        exact (mul_eq_zero.mp h0).resolve_left hne
      have hcs := vandermonde_zero hv0 hv S (fun s' => f (s', n) * v ^ (s' * (n : ℤ))) hvan s hs
      exact (mul_eq_zero.mp hcs).resolve_right (zpow_ne_zero _ hv0)
    · by_contra hne
      exact hs (Finset.mem_image.mpr ⟨(s, n), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, rfl⟩, rfl⟩)

end OMA.S_mo_490589_Proof

open OMA.S_mo_490589 OMA.S_mo_490589_Proof

theorem OMA.solution : type_of% @OMA.S_mo_490589.main :=
  fun v hv0 hv => ⟨part1 v hv, part2 v hv0 hv, part3 v hv0 hv, part4 v hv0 hv⟩
