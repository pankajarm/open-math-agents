import OMAStatements.S_mo_498188_c2
import Mathlib

namespace MoebiusFrac
open OMA.S_mo_498188_c2

private lemma N_succ (k : ℕ) : N (k + 1) = N k * Nat.nth Nat.Prime k := Finset.prod_range_succ _ _

private lemma N_pos (k : ℕ) : N k ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => (Nat.prime_nth_prime i).ne_zero

private lemma cop (k : ℕ) : (N k).Coprime (Nat.nth Nat.Prime k) := by
  refine Nat.Coprime.prod_left fun i hi => ?_
  refine (Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime k)).2 fun h => ?_
  have := Nat.nth_injective Nat.infinite_setOfPred_prime h
  simp [this] at hi

private lemma recur (k : ℕ) (α : ℝ) : f (k + 1) α = f k α - f k (Nat.nth Nat.Prime k * α) := by
  classical
  have hp := Nat.prime_nth_prime k
  have hc := cop k
  set p := Nat.nth Nat.Prime k
  have hd : (N k * p).divisors = (N k).divisors ∪ (N k).divisors.image (· * p) := by
    rw [Nat.divisors_mul, hp.divisors]
    ext x
    simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, b, rfl | rfl, rfl⟩
      · left; simpa using ha
      · right; exact ⟨a, ha, rfl⟩
    · rintro (h | ⟨a, ha, rfl⟩)
      · exact ⟨x, h, 1, Or.inl rfl, by simp⟩
      · exact ⟨a, ha, p, Or.inr rfl, rfl⟩
  have hdis : Disjoint (N k).divisors ((N k).divisors.image (· * p)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx'
    have h1 : p ∣ N k := (dvd_mul_left p a).trans (Nat.dvd_of_mem_divisors hx)
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc.symm h1)
  rw [f, N_succ, hd, Finset.sum_union hdis, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hp.pos h),
    f, f, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnp : n.Coprime p := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hn) hc
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hnp, ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  rw [show α * (n * p) = p * α * n by ring]
  ring

/-- Signed divisors of the product of the primes in the list. -/
private def L : List ℕ → List (ℤ × ℕ)
  | [] => [(1, 1)]
  | p :: l => L l ++ (L l).map fun x => (-x.1, p * x.2)

private noncomputable def val (l : List (ℤ × ℕ)) (α : ℝ) : ℝ := (l.map fun x => (x.1 : ℝ) * ψ (α * x.2)).sum

private lemma val_L (p : ℕ) (l : List ℕ) (α : ℝ) : val (L (p :: l)) α = val (L l) α - val (L l) (p * α) := by
  simp only [val, L, List.map_append, List.sum_append, List.map_map]
  rw [sub_eq_add_neg]
  congr 1
  induction L l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Function.comp]
    push_cast
    rw [show α * (p * x.2) = p * α * x.2 by ring]; ring

private lemma f5 (α : ℝ) : f 5 α = val (L [11, 7, 5, 3, 2]) α := by
  have h0 : ∀ α, f 0 α = val (L []) α := fun α => by simp [f, N, val, L]
  have h1 : ∀ α, f 1 α = val (L [2]) α := fun α => by
    rw [recur, val_L, h0, h0, Nat.nth_prime_zero_eq_two]
  have h2 : ∀ α, f 2 α = val (L [3, 2]) α := fun α => by
    rw [recur, val_L, h1, h1, Nat.nth_prime_one_eq_three]
  have h3 : ∀ α, f 3 α = val (L [5, 3, 2]) α := fun α => by
    rw [recur, val_L, h2, h2, Nat.nth_prime_two_eq_five]
  have h4 : ∀ α, f 4 α = val (L [7, 5, 3, 2]) α := fun α => by
    rw [recur, val_L, h3, h3, Nat.nth_prime_three_eq_seven]
  rw [recur, val_L, h4, h4, Nat.nth_prime_four_eq_eleven]

/-- The integer part of `f`: the sum of the signed values `⌊n m / 2310⌋`. -/
private def S (l : List (ℤ × ℕ)) (m : ℕ) : ℤ := (l.map fun x => x.1 * ((m * x.2 / 2310 : ℕ) : ℤ)).sum

private lemma val_eq (l : List (ℤ × ℕ)) (hl : ∀ x ∈ l, x.2 ∣ 2310) (α : ℝ) (m : ℕ) (h1 : (m : ℝ) ≤ 2310 * α)
    (h2 : 2310 * α < m + 1) :
    val l α = α * ((l.map fun x => x.1 * (x.2 : ℤ)).sum : ℤ) - S l m - ((l.map fun x => x.1).sum : ℤ) / 2 := by
  induction l with
  | nil => simp [val, S]
  | cons x l ih =>
    have hi := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    obtain ⟨d, hd⟩ := hl x List.mem_cons_self
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
    have hx0 : 0 < x.2 := Nat.pos_of_ne_zero (by intro h; rw [h] at hd; simp at hd)
    have hfl : ⌊α * x.2⌋ = ((m * x.2 / 2310 : ℕ) : ℤ) := by
      have e1 : α * x.2 = (2310 * α) / d := by
        have : (2310 : ℝ) = x.2 * d := by exact_mod_cast hd
        rw [this]; field_simp
      have e2 : ⌊2310 * α⌋ = (m : ℤ) := Int.floor_eq_iff.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have e3 : m * x.2 / 2310 = m / d := by rw [hd, mul_comm m, Nat.mul_div_mul_left _ _ hx0]
      rw [e1, Int.floor_div_natCast, e2, e3]; simp
    simp only [val, S, List.map_cons, List.sum_cons] at hi ⊢
    rw [hi, ψ, hfl]
    push_cast
    ring

private lemma facts : (∀ x ∈ L [11, 7, 5, 3, 2], x.2 ∣ 2310) ∧
    ((L [11, 7, 5, 3, 2]).map fun x => x.1 * (x.2 : ℤ)).sum = -480 ∧ ((L [11, 7, 5, 3, 2]).map fun x => x.1).sum = 0 ∧
    S (L [11, 7, 5, 3, 2]) 113 = -26 := by decide +kernel

private lemma table : ∀ m : Fin 2310, -5820 ≤ -480 * ((m : ℕ) + 1 : ℤ) - 2310 * S (L [11, 7, 5, 3, 2]) m ∧
    -480 * ((m : ℕ) : ℤ) - 2310 * S (L [11, 7, 5, 3, 2]) m ≤ 5820 := by decide +kernel

private lemma per (k : ℕ) (α : ℝ) (j : ℤ) : f k (α - j) = f k α := by
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  rw [ψ, ψ, show (α - j) * (n : ℝ) = α * n - ((j * n : ℤ) : ℝ) by push_cast; ring, Int.floor_sub_intCast]
  push_cast; ring

private lemma bound5 (α : ℝ) : |f 5 α| ≤ 194 / 77 := by
  rw [← per 5 α ⌊α⌋]
  have h0 : 0 ≤ α - ⌊α⌋ := sub_nonneg.2 (Int.floor_le α)
  have h1 : α - ⌊α⌋ < 1 := by linarith [Int.lt_floor_add_one α]
  set β := α - ⌊α⌋
  have hm1 := Nat.floor_le (show 0 ≤ 2310 * β by linarith)
  have hm2 := Nat.lt_floor_add_one (2310 * β)
  have hm : ⌊2310 * β⌋₊ < 2310 := by
    rw [Nat.floor_lt (by linarith)]; push_cast; linarith
  have t := table ⟨_, hm⟩
  simp only at t
  obtain ⟨t1, t2⟩ := t
  obtain ⟨f1, f2, f3, -⟩ := facts
  rw [f5, val_eq _ f1 β _ hm1 hm2, f2, f3]
  generalize S (L [11, 7, 5, 3, 2]) ⌊2310 * β⌋₊ = s at *
  generalize ⌊2310 * β⌋₊ = m at *
  have t1' : (-5820 : ℝ) ≤ -480 * ((m : ℝ) + 1) - 2310 * s := by exact_mod_cast t1
  have t2' : -480 * (m : ℝ) - 2310 * s ≤ 5820 := by exact_mod_cast t2
  push_cast
  rw [abs_le]
  constructor <;> linarith

private lemma bound (j : ℕ) : ∀ α, |f (5 + j) α| ≤ 194 / 77 * 2 ^ j := by
  induction j with
  | zero => intro α; simpa using bound5 α
  | succ j ih =>
    intro α
    rw [← add_assoc, recur]
    have := (abs_sub (f (5 + j) α) (f (5 + j) (Nat.nth Nat.Prime (5 + j) * α))).trans (add_le_add (ih _) (ih _))
    rw [pow_succ]; linarith

end MoebiusFrac

open MoebiusFrac OMA.S_mo_498188_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_498188_c2.main := by
  refine ⟨fun k α hk => ?_, recur, ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    simpa using bound j α
  · obtain ⟨f1, f2, f3, f4⟩ := facts
    rw [f5, val_eq _ f1 _ 113 (by norm_num) (by norm_num), f2, f3, f4]
    norm_num
