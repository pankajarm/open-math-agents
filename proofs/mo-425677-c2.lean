import OMAStatements.S_mo_425677_c2
import Mathlib

/-!
Bailey's lemma in number theory, https://mathoverflow.net/questions/425677
Credit: @pankajarm
Question asked by gagamaga.
Proof of the PARTIAL answer: the limiting case ρ₁, ρ₂ → ∞ of Bailey's lemma and the Bailey chain.
The identity for the sum over i ≤ n is proved by induction on n for all a at once, splitting
1 - q^(n+1) = (1 - q^(n+1-i)) + q^(n+1-i) (1 - q^i); the step itself follows by exchanging the
two sums and applying the identity with a replaced by a q^(2r).
-/

namespace BaileyLimitC2

open OMA.S_mo_425677_c2 Finset

variable {K : Type} [Field K]

lemma qp_zero (x q : K) : qPoch x q 0 = 1 := by simp [qPoch]

lemma qp_succ (x q : K) (n : ℕ) : qPoch x q (n + 1) = qPoch x q n * (1 - x * q ^ n) := by
  simp [qPoch, prod_range_succ]

lemma qp_add (x q : K) (m k : ℕ) : qPoch x q (m + k) = qPoch x q m * qPoch (x * q ^ m) q k := by
  simp [qPoch, prod_range_add, pow_add, mul_assoc]

lemma qp_succ' (x q : K) (n : ℕ) : qPoch x q (n + 1) = (1 - x) * qPoch (x * q) q n := by
  rw [add_comm, qp_add]; simp [qPoch]

lemma qq_ne (q : K) (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0) (n : ℕ) : qPoch q q n ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => by simpa [pow_succ'] using hq i

lemma bq_ne (b q : K) (hb : ∀ k : ℕ, 1 - b * q ^ (k + 1) ≠ 0) (n : ℕ) : qPoch (b * q) q n ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => by simpa [pow_succ', mul_assoc] using hb i

/-- The sum of the identity. -/
def F (q b : K) (m : ℕ) : K :=
  ∑ i ∈ range (m + 1), b ^ i * q ^ (i ^ 2) / (qPoch q q (m - i) * qPoch q q i * qPoch (b * q) q i)

lemma recur (q : K) (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0) (m : ℕ) (b : K)
    (hb : ∀ k : ℕ, 1 - b * q ^ (k + 1) ≠ 0) :
    (1 - q ^ (m + 1)) * qPoch (b * q) q (m + 1) * F q b (m + 1) =
      (1 - b * q ^ (m + 1)) * qPoch (b * q) q m * F q b m +
        b * q ^ (m + 1) * qPoch (b * q * q) q m * F q (b * q) m := by
  have hb' : ∀ k : ℕ, 1 - b * q * q ^ (k + 1) ≠ 0 := fun k => by
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hb (k + 1)
  have Q := qq_ne q hq
  have B := bq_ne b q hb
  have B' := bq_ne (b * q) q hb'
  unfold F
  rw [mul_sum, mul_sum, mul_sum]
  have split : ∀ i ∈ range (m + 1 + 1), (1 - q ^ (m + 1)) * qPoch (b * q) q (m + 1) *
        (b ^ i * q ^ (i ^ 2) / (qPoch q q (m + 1 - i) * qPoch q q i * qPoch (b * q) q i)) =
      (1 - q ^ (m + 1 - i)) * qPoch (b * q) q (m + 1) *
        (b ^ i * q ^ (i ^ 2) / (qPoch q q (m + 1 - i) * qPoch q q i * qPoch (b * q) q i)) +
      q ^ (m + 1 - i) * (1 - q ^ i) * qPoch (b * q) q (m + 1) *
        (b ^ i * q ^ (i ^ 2) / (qPoch q q (m + 1 - i) * qPoch q q i * qPoch (b * q) q i)) := by
    intro i hi
    have hi' : i ≤ m + 1 := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [← add_mul, ← add_mul]; congr 2
    rw [mul_sub, ← pow_add, Nat.sub_add_cancel hi']; ring
  rw [sum_congr rfl split]
  rw [sum_add_distrib]
  congr 1
  · rw [sum_range_succ, Nat.sub_self, pow_zero, sub_self, zero_mul, zero_mul, add_zero]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hi))
    rw [show i + j + 1 - i = j + 1 by omega, show i + j - i = j by omega, qp_succ q q j,
      qp_succ (b * q) q (i + j)]
    have h1 : 1 - q * q ^ j ≠ 0 := by simpa [pow_succ'] using hq j
    have h2 := Q j; have h3 := Q i; have h4 := B i
    rw [show q * q ^ j = q ^ (j + 1) by ring] at h1 ⊢
    field_simp
    ring
  · rw [sum_range_succ', pow_zero, sub_self, mul_zero, zero_mul, zero_mul, add_zero]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk))
    rw [show k + j + 1 - (k + 1) = j by omega, show k + j - k = j by omega, qp_succ q q k,
      qp_succ' (b * q) q (k + j), qp_succ' (b * q) q k, qp_add (b * q * q) q k j]
    have h6 := B' (k + j); have h7 := bq_ne (b * q * q) q (fun t => by
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hb (t + 2)) j
    rw [qp_add (b * q * q) q k j] at h6
    have h1 : 1 - q * q ^ k ≠ 0 := by simpa [pow_succ'] using hq k
    have h2 := Q j; have h3 := Q k; have h4 := B' k
    have h5 : 1 - b * q ≠ 0 := by simpa using hb 0
    rw [show q * q ^ k = q ^ (k + 1) by ring] at h1 ⊢
    field_simp
    ring

lemma core (q : K) (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0) :
    ∀ (m : ℕ) (b : K), (∀ k : ℕ, 1 - b * q ^ (k + 1) ≠ 0) →
      F q b m = 1 / (qPoch q q m * qPoch (b * q) q m) := by
  intro m
  induction m with
  | zero => intro b _; simp [F, qPoch]
  | succ m ih =>
    intro b hb
    have hb' : ∀ k : ℕ, 1 - b * q * q ^ (k + 1) ≠ 0 := fun k => by
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hb (k + 1)
    have R := recur q hq m b hb
    rw [ih b hb, ih (b * q) hb'] at R
    have Q := qq_ne q hq
    have B := bq_ne b q hb
    have B' := bq_ne (b * q) q hb'
    have h1 : 1 - q ^ (m + 1) ≠ 0 := hq m
    have h4 := Q m; have h5 := B m; have h6 := B' m
    have R2 : (1 - b * q ^ (m + 1)) * qPoch (b * q) q m * (1 / (qPoch q q m * qPoch (b * q) q m)) +
        b * q ^ (m + 1) * qPoch (b * q * q) q m * (1 / (qPoch q q m * qPoch (b * q * q) q m)) =
        1 / qPoch q q m := by
      generalize qPoch (b * q) q m = P1 at h5 ⊢
      generalize qPoch (b * q * q) q m = P2 at h6 ⊢
      field_simp; ring
    have h2 : 1 - q * q ^ m ≠ 0 := by simpa [pow_succ'] using hq m
    have E : (1 - q ^ (m + 1)) * qPoch (b * q) q (m + 1) * F q b (m + 1) =
        (1 - q ^ (m + 1)) * qPoch (b * q) q (m + 1) *
          (1 / (qPoch q q (m + 1) * qPoch (b * q) q (m + 1))) := by
      rw [R, R2, qp_succ q q m]
      have h7 := B (m + 1)
      rw [show q * q ^ m = q ^ (m + 1) by ring] at h2 ⊢
      field_simp
    exact mul_left_cancel₀ (mul_ne_zero h1 (B (m + 1))) E

lemma inner (a q : K) (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0)
    (ha : ∀ k : ℕ, 1 - a * q ^ (k + 1) ≠ 0) (α : ℕ → K) (r m : ℕ) :
    ∑ i ∈ range (m + 1), a ^ (r + i) * q ^ ((r + i) ^ 2) *
        (α r / (qPoch q q i * qPoch (a * q) q (r + i + r))) / qPoch q q (m - i) =
      stepAlpha a q α r / (qPoch q q m * qPoch (a * q) q (r + m + r)) := by
  set b := a * q ^ (2 * r) with hbdef
  have hb : ∀ k : ℕ, 1 - b * q ^ (k + 1) ≠ 0 := fun k => by
    rw [hbdef, mul_assoc, ← pow_add]; simpa [add_assoc, add_comm, add_left_comm] using ha (2 * r + k)
  have hF := core q hq m b hb
  have Q := qq_ne q hq
  have A := bq_ne a q ha
  have B := bq_ne b q hb
  have e : ∀ t, qPoch (a * q) q (r + t + r) = qPoch (a * q) q (2 * r) * qPoch (b * q) q t := by
    intro t
    rw [show r + t + r = 2 * r + t by ring, qp_add, hbdef]
    congr 1; ring
  have key : ∀ i ∈ range (m + 1), a ^ (r + i) * q ^ ((r + i) ^ 2) *
        (α r / (qPoch q q i * qPoch (a * q) q (r + i + r))) / qPoch q q (m - i) =
      (a ^ r * q ^ (r ^ 2) * α r / qPoch (a * q) q (2 * r)) *
        (b ^ i * q ^ (i ^ 2) / (qPoch q q (m - i) * qPoch q q i * qPoch (b * q) q i)) := by
    intro i _
    rw [e i, hbdef]
    have h1 := Q i; have h2 := Q (m - i); have h3 := A (2 * r); have h4 := B i
    rw [hbdef] at h4
    field_simp
    ring
  rw [sum_congr rfl key, ← mul_sum]
  change _ * F q b m = _
  rw [hF, e m, stepAlpha]
  have h2 := Q m; have h3 := A (2 * r); have h4 := B m
  field_simp

lemma step (a q : K) (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0)
    (ha : ∀ k : ℕ, 1 - a * q ^ (k + 1) ≠ 0) (α β : ℕ → K) (hab : IsBaileyPair a q α β) :
    IsBaileyPair a q (stepAlpha a q α) (stepBeta a q β) := by
  intro n
  let f : ℕ → ℕ → K := fun r i => a ^ (r + i) * q ^ ((r + i) ^ 2) *
      (α r / (qPoch q q i * qPoch (a * q) q (r + i + r))) / qPoch q q (n - (r + i))
  calc stepBeta a q β n
      = ∑ j ∈ range (n + 1), ∑ r ∈ range (j + 1), f r (j - r) := by
        unfold stepBeta
        refine sum_congr rfl fun j _ => ?_
        rw [hab j, mul_sum, sum_div]
        refine sum_congr rfl fun r hr => ?_
        have : r + (j - r) = j := by have := mem_range.1 hr; omega
        simp only [f, this]
    _ = ∑ r ∈ range (n + 1), ∑ i ∈ range (n + 1 - r), f r i := sum_range_diag_flip (n + 1) f
    _ = _ := by
        refine sum_congr rfl fun r hr => ?_
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hr))
        rw [show r + m + 1 - r = m + 1 by omega, show r + m - r = m by omega]
        have := inner a q hq ha α r m
        rw [← this]
        refine sum_congr rfl fun i hi => ?_
        simp only [f]
        congr 2
        omega

end BaileyLimitC2

open BaileyLimitC2 in
theorem OMA.solution : type_of% @OMA.S_mo_425677_c2.main := by
  intro K _ a q α β hq ha hab
  refine ⟨fun n => ?_, step a q hq ha α β hab, fun k => ?_⟩
  · have := core q hq n a ha
    exact this
  · induction k with
    | zero => exact hab
    | succ k ih => exact step a q hq ha _ _ ih
