import OMAStatements.S_mo_250958
import Mathlib
-- Credit: @pankajarm

namespace OMA.P250958
open OMA.S_mo_250958

theorem b_mul {G : Type} [Group G] (z : G) (hz : z * z = 1) (a b : Bool) :
    bit z a * bit z b = bit z (xor a b) := by
  cases a <;> cases b <;> simp [bit, hz]

theorem b_comm {G : Type} [Group G] (z : G) (hc : ∀ a, z * a = a * z) (a : Bool) (g : G) :
    bit z a * g = g * bit z a := by
  cases a <;> simp [bit, hc]

theorem swap1 {G : Type} [Group G] (z p q : G) (h : p * q = z * (q * p)) (a : Bool) :
    bit p a * q = bit z a * (q * bit p a) := by
  cases a <;> simp [bit, h]

theorem comm_word {G : Type} [Group G] (z : G) (e : ℕ → G) (x : ℕ → Bool)
    (hz : z * z = 1) (hc : ∀ a, z * a = a * z) (k : ℕ)
    (hrel : ∀ i, i < k → e i * e k = z * (e k * e i)) :
    ∀ m, m ≤ k → word e x m * e k = bit z (total x m) * (e k * word e x m) := by
  intro m
  induction m with
  | zero => intro _; simp [word, total, bit]
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := swap1 z (e m) (e k) (hrel m (by omega)) (x m)
    calc word e x (m + 1) * e k = bit (e m) (x m) * (word e x m * e k) := by
          simp only [word, mul_assoc]
      _ = bit (e m) (x m) * (bit z (total x m) * (e k * word e x m)) := by rw [h1]
      _ = bit z (total x m) * ((bit (e m) (x m) * e k) * word e x m) := by
          rw [← mul_assoc, ← b_comm z hc (total x m) (bit (e m) (x m)), mul_assoc,
            mul_assoc]
      _ = bit z (total x m) * (bit z (x m) * (e k * (bit (e m) (x m) * word e x m))) := by
          rw [h2]; simp only [mul_assoc]
      _ = bit z (total x (m + 1)) * (e k * word e x (m + 1)) := by
          rw [← mul_assoc, b_mul z hz]
          simp only [total, word]
          rw [Bool.xor_comm]

theorem comm_word_bit {G : Type} [Group G] (z : G) (e : ℕ → G) (x : ℕ → Bool)
    (hz : z * z = 1) (hc : ∀ a, z * a = a * z) (k : ℕ)
    (hrel : ∀ i, i < k → e i * e k = z * (e k * e i)) (b : Bool) :
    word e x k * bit (e k) b = bit z (total x k && b) * (bit (e k) b * word e x k) := by
  cases b
  · simp [bit]
  · simpa [bit] using comm_word z e x hz hc k hrel k le_rfl

theorem core {G : Type} [Group G] (z : G) (e : ℕ → G) (x y : ℕ → Bool)
    (hz : z * z = 1) (hc : ∀ a, z * a = a * z) : ∀ n : ℕ,
    (∀ i, i < n → e i * e i = 1) →
    (∀ i j, i < j → j < n → e i * e j = z * (e j * e i)) →
    word e x n * word e y n = bit z (whitney x y n) * word e (fun i => xor (x i) (y i)) n := by
  intro n
  induction n with
  | zero => intro _ _; simp [word, whitney, bit]
  | succ n ih =>
    intro hsq hrel
    have ih' := ih (fun i hi => hsq i (by omega)) (fun i j hij hj => hrel i j hij (by omega))
    have hcw := comm_word_bit z e x hz hc n (fun i hi => hrel i n hi (by omega)) (y n)
    have hee := b_mul (e n) (hsq n (by omega)) (x n) (y n)
    calc word e x (n + 1) * word e y (n + 1)
        = bit (e n) (x n) * ((word e x n * bit (e n) (y n)) * word e y n) := by
          simp only [word, mul_assoc]
      _ = bit (e n) (x n) * ((bit z (total x n && y n) * (bit (e n) (y n) * word e x n))
            * word e y n) := by rw [hcw]
      _ = bit z (total x n && y n) * ((bit (e n) (x n) * bit (e n) (y n))
            * (word e x n * word e y n)) := by
          simp only [mul_assoc]
          rw [← mul_assoc, ← b_comm z hc _ (bit (e n) (x n))]
          simp only [mul_assoc]
      _ = bit z (total x n && y n) * (bit (e n) (xor (x n) (y n))
            * (bit z (whitney x y n) * word e (fun i => xor (x i) (y i)) n)) := by
          rw [hee, ih']
      _ = bit z (whitney x y (n + 1)) * word e (fun i => xor (x i) (y i)) (n + 1) := by
          rw [← mul_assoc (bit (e n) _), ← b_comm z hc (whitney x y n), mul_assoc,
            ← mul_assoc (bit z _), b_mul z hz]
          simp only [whitney, word]

end OMA.P250958

open OMA.S_mo_250958 in
theorem OMA.solution : type_of% @OMA.S_mo_250958.main := by
  intro G _ z e n hz hc hsq hrel x y a b c
  have hcore := OMA.P250958.core z e x y hz hc n hsq hrel
  have hab : (bit z a * word e x n) * (bit z b * word e y n)
      = bit z (xor a b) * (word e x n * word e y n) := by
    rw [← OMA.P250958.b_mul z hz, mul_assoc, mul_assoc, ← mul_assoc (word e x n),
      ← OMA.P250958.b_comm z hc b (word e x n)]
    simp only [mul_assoc]
  rw [hab, hcore, ← mul_assoc, ← mul_assoc, OMA.P250958.b_mul z hz, OMA.P250958.b_mul z hz]
  congr 2
  cases a <;> cases b <;> cases c <;> cases whitney x y n <;> rfl
