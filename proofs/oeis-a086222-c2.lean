import OMAStatements.S_oeis_a086222_c2
import Mathlib

/-!
Two parts.

Part 1, the parent conjunct, kept word for word and proved here rather than assumed: Layman's two
conjectures a(p*q) = 13 and a(p^2) = 6. The argument is the one merged upstream as
proofs/oeis-a086222.lean: list the divisors of the argument as the image of a strictly monotone map
from a finite index type, carry the least common multiple over to that index type, and count the
admissible index triples. The author of that file is not named in it and no repository search is
available from this session, so the author could not be read here.

Part 2, added by this edition: the value at every prime power, a(p^e) = binomial(e + 2, 2). The
divisors of p^e are the e + 1 powers p^i with i <= e; the least common multiple of two powers of p
is the power at the larger exponent, so a nondecreasing triple p^x, p^y, p^z of divisors has least
common multiple p^e exactly when z = e; the count is therefore the number of pairs x <= y <= e,
which is 1 + 2 + ... + (e + 1) = binomial(e + 2, 2). Nothing of Part 1 is used in Part 2.
-/

open OMA.S_oeis_a086222_c2

namespace A086222C2

/-- The triple count through a finite index type carrying the divisors. -/
lemma count {n : ℕ} (f : Fin n → ℕ) (N : ℕ) (J : Fin n → Fin n → Fin n) (top : Fin n)
    (hdiv : N.divisors = Finset.univ.image f) (hmono : StrictMono f)
    (hlcm : ∀ i j, Nat.lcm (f i) (f j) = f (J i j)) (htop : f top = N) :
    a N = ∑ i, ∑ j, ∑ l, if i ≤ j ∧ j ≤ l ∧ J i (J j l) = top then 1 else 0 := by
  subst htop; simp only [a, hdiv, Finset.sum_image fun _ _ _ _ h => hmono.injective h, hmono.le_iff_le, hlcm,
    hmono.injective.eq_iff]

lemma pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) : a (p * q) = 13 := by
  have := hp.two_le; have := hq.two_le
  rw [count ![1, p, q, p * q] _ (fun i j => if i = 0 then j else if j = 0 then i else if i = j then i else 3) 3]
  · decide
  · ext d; simp [Nat.divisors_mul, hp.divisors, hq.divisors, Finset.mem_mul, Fin.exists_fin_succ]; aesop
  · simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, hlt]; constructor <;> nlinarith
  · have := ((Nat.coprime_primes hp hq).2 hlt.ne).lcm_eq_mul
    intro i j; fin_cases i <;> fin_cases j <;> simp [this, Nat.lcm_comm q p, Nat.lcm_eq_right, Nat.lcm_eq_left]
  · rfl

lemma sq {p : ℕ} (hp : p.Prime) : a (p ^ 2) = 6 := by
  have := hp.two_le
  rw [count ![1, p, p ^ 2] _ (fun i j => max i j) 2]
  · decide
  · ext d; simp [hp.divisors_sq, Fin.exists_fin_succ]; aesop
  · simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ]; constructor <;> nlinarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Nat.lcm_eq_right, Nat.lcm_eq_left, pow_two]
  · rfl

/-- The least common multiple of two powers of the same base is the power at the larger exponent. -/
lemma lcm_pow (p i j : ℕ) : Nat.lcm (p ^ i) (p ^ j) = p ^ max i j := by
  rcases le_total i j with h | h
  · rw [max_eq_right h, Nat.lcm_eq_right (pow_dvd_pow p h)]
  · rw [max_eq_left h, Nat.lcm_eq_left (pow_dvd_pow p h)]

/-- The number of indices below `n` that are at least `x`. -/
lemma cnt (x : ℕ) : ∀ n : ℕ, (∑ y ∈ Finset.range n, if x ≤ y then 1 else 0) = n - x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; split <;> omega

/-- The triangular sum `n + (n-1) + ... + 1`. -/
lemma tri (n : ℕ) : 2 * (∑ x ∈ Finset.range n, (n - x)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : ∀ x ∈ Finset.range n, n + 1 - x = (n - x) + 1 := by
      intro x hx; simp only [Finset.mem_range] at hx; omega
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hx : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    omega

/-- The value of A086222 at a prime power. -/
lemma ppow {p : ℕ} (hp : p.Prime) (e : ℕ) : a (p ^ e) = (e + 2).choose 2 := by
  have hinj : Function.Injective (p ^ ·) := Nat.pow_right_injective hp.two_le
  have hle : ∀ i j : ℕ, p ^ i ≤ p ^ j ↔ i ≤ j := fun i j =>
    Nat.pow_le_pow_iff_right hp.one_lt
  have key : ∀ x y z : ℕ,
      (if p ^ x ≤ p ^ y ∧ p ^ y ≤ p ^ z ∧ Nat.lcm (p ^ x) (Nat.lcm (p ^ y) (p ^ z)) = p ^ e
        then 1 else 0) = (if x ≤ y ∧ y ≤ z ∧ z = e then 1 else 0) := by
    intro x y z
    rw [lcm_pow, lcm_pow]
    have h : (p ^ max x (max y z) = p ^ e) ↔ max x (max y z) = e := hinj.eq_iff
    simp only [hle, h]
    have hiff : (x ≤ y ∧ y ≤ z ∧ max x (max y z) = e) ↔ (x ≤ y ∧ y ≤ z ∧ z = e) := by
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
    simp only [hiff]
  have inner : ∀ x y : ℕ, y ≤ e →
      (∑ z ∈ Finset.range (e + 1), if x ≤ y ∧ y ≤ z ∧ z = e then 1 else 0)
        = if x ≤ y then 1 else 0 := by
    intro x y hy
    have h : ∀ z ∈ Finset.range (e + 1),
        (if x ≤ y ∧ y ≤ z ∧ z = e then 1 else 0)
          = if z = e then (if x ≤ y then 1 else 0) else 0 := by
      intro z _
      by_cases hz : z = e
      · subst hz; simp [hy]
      · simp [hz]
    rw [Finset.sum_congr rfl h]
    simp
  simp only [a, Nat.sum_divisors_prime_pow hp, key]
  rw [Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y hy => inner x y (by simpa [Nat.lt_succ_iff] using hy)]
  have hS : ∀ x : ℕ, (∑ y ∈ Finset.range (e + 1), if x ≤ y then 1 else 0) = e + 1 - x :=
    fun x => cnt x (e + 1)
  rw [Finset.sum_congr rfl fun x _ => hS x]
  show (∑ x ∈ Finset.range (e + 1), (e + 1 - x)) = (e + 2).choose 2
  have h1 := tri (e + 1)
  have h2 : (e + 2).choose 2 = (e + 2) * (e + 1) / 2 := by
    rw [Nat.choose_two_right]
    simp
  have h3 : (e + 1) * (e + 1 + 1) = (e + 2) * (e + 1) := by ring
  omega

end A086222C2

theorem OMA.solution : type_of% @OMA.S_oeis_a086222_c2.main :=
  ⟨⟨fun p q hp hq hne => (lt_or_gt_of_ne hne).elim (A086222C2.pq hp hq)
      fun h => mul_comm p q ▸ A086222C2.pq hq hp h,
    fun _ => A086222C2.sq⟩,
   fun _ e hp => A086222C2.ppow hp e⟩
