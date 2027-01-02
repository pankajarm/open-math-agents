import OMAStatements.S_oeis_a279683_c2
import Mathlib

/-
Proof of the completing edition oeis-a279683-c2.

Part (2) is the parent's proof of the Wolstenholme congruence (statement credited to @max-otc, proof
now on the upstream default branch by @antanairesis, pull request 100406, merged 2026-11-30; the conjecture is due to Amiram Eldar and Thomas Ordowski). It is
copied with credit into the namespace Parent279683 below; only the namespace names and the statement
namespace it opens are changed, and its final theorem is renamed parent_main. Its own summary: Pascal's
identity and absorption eliminate the recurrence for a; after clearing factorial denominators the
argument takes place in ZMod (p^4); pairing reciprocal terms in two ways gives 8pB = 6pH; the paired
binomial product, expanded using p^4 = 0, gives C - 1 = 2pH with C = choose(2p - 1, p - 1); hence
16 a(p) = -(p - 1)! (C - 1) for primes p >= 5, where 16 and (p - 1)! are units; p = 2, 3 are checked
directly.

Part (1) is new (namespace Count279683). A potential phi counts, for each entry x that is not larger
than every entry before it, 2 ^ (number of earlier entries smaller than x). If the first descent puts
y after the increasing block Q, one MTF move lowers phi by exactly 1 (phi_step): y loses
2 ^ j, where j entries of Q are below y, and those j entries, now preceded by y, gain
1 + 2 + ... + 2 ^ (j - 1) = 2 ^ j - 1. A sorted list has phi = 0, so the number of moves of a
list with distinct entries is phi (moves_eq). Summing over permutations by splitting off the last
entry v (perms_eq) adds 2 ^ (rank of v) when v is not the largest entry, which sums to 2 ^ (n - 1) - 1
(sum_cost); with (n - 1)! permutations of the rest this is the recurrence of a (total_gen).
-/

namespace Parent279683

open Finset OMA.S_oeis_a279683_c2

private def S (n : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 n, ((n.choose k : ℚ) - 1) / (k : ℚ)

private theorem S_succ (n : ℕ) :
    S (n + 1) = S n + 2 * ((2 : ℚ) ^ n - 1) / ((n : ℚ) + 1) := by
  have hrange : range (n + 1) = insert 0 (Icc 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hsum := Nat.sum_range_choose (n + 1)
  rw [sum_range_succ, hrange, sum_insert (by simp), Nat.choose_zero_right,
    Nat.choose_self] at hsum
  have hmiddle : (∑ k ∈ Icc 1 n, ((n + 1).choose k : ℚ)) = 2 * ((2 : ℚ)^n - 1) := by
    have hcast : (1 : ℚ) + (∑ k ∈ Icc 1 n, ((n + 1).choose k : ℚ)) + 1 =
        (2 : ℚ) ^ (n + 1) := by exact_mod_cast hsum
    rw [pow_succ] at hcast
    linarith
  unfold S
  rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.choose_self]
  simp only [Nat.cast_one, sub_self, zero_div, add_zero]
  rw [← hmiddle, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hkpos : 0 < k := (mem_Icc.mp hk).1
  have hk' : k - 1 + 1 = k := by omega
  have hpas := Nat.choose_succ_succ' n (k - 1)
  have habs := Nat.add_one_mul_choose_eq n (k - 1)
  rw [hk'] at hpas habs
  have hpasQ : ((n + 1).choose k : ℚ) = (n.choose (k - 1) : ℚ) + (n.choose k : ℚ) := by
    exact_mod_cast hpas
  have habsQ : ((n : ℚ) + 1) * (n.choose (k - 1) : ℚ) =
      ((n + 1).choose k : ℚ) * (k : ℚ) := by exact_mod_cast habs
  have hdiv : (n.choose (k - 1) : ℚ) / (k : ℚ) =
      ((n + 1).choose k : ℚ) / ((n : ℚ) + 1) :=
    (div_eq_div_iff (by positivity) (by positivity)).2 (by linear_combination habsQ)
  nth_rw 1 [hpasQ]
  rw [show (n.choose (k - 1) : ℚ) + (n.choose k : ℚ) - 1 =
    ((n.choose k : ℚ) - 1) + (n.choose (k - 1) : ℚ) by ring, add_div, hdiv]

theorem recurrence_elimination (n : ℕ) :
    (2 : ℚ) * (a n : ℚ) =
      (n.factorial : ℚ) * ∑ k ∈ Icc 1 n, ((n.choose k : ℚ) - 1) / (k : ℚ) := by
  change (2 : ℚ) * (a n : ℚ) = (n.factorial : ℚ) * S n
  induction n with
  | zero => simp [a, S]
  | succ n ih =>
    have hpow : 1 ≤ (2 : ℕ)^n := Nat.succ_le_of_lt (by positivity)
    have ha : (a (n + 1) : ℚ) = (a n : ℚ) * ((n : ℚ) + 1) +
        (n.factorial : ℚ) * ((2 : ℚ)^n - 1) := by
      rw [a]
      push_cast [Nat.cast_sub hpow]
      rfl
    rw [ha, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, S_succ]
    field_simp
    linear_combination ((n : ℚ) + 1) * ih

end Parent279683

namespace Parent279683

open Finset OMA.S_oeis_a279683_c2

abbrev R (p : ℕ) := ZMod (p ^ 4)

def D (p : ℕ) : ℕ := (p - 1).factorial

def H (p : ℕ) : R p := ∑ k ∈ Icc 1 (p - 1), (k : R p)⁻¹

def B (p : ℕ) : R p := ∑ k ∈ Icc 1 (p - 1), (p.choose k : R p) * (k : R p)⁻¹

theorem prime_pow_four_zero (p : ℕ) : (p : R p)^4 = 0 := by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self (p ^ 4)

theorem index_isUnit {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    IsUnit (k : R p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
    (fun hd => (Nat.not_le_of_gt hkp) (Nat.le_of_dvd hk hd))

theorem D_isUnit {p : ℕ} (hp : p.Prime) : IsUnit (D p : R p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
    (fun hd => (Nat.not_le_of_gt (Nat.sub_lt hp.pos (by decide : 0 < 1))) (hp.dvd_factorial.mp hd))

theorem sixteen_isUnit {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : IsUnit (16 : R p) := by
  have h2 := (index_isUnit (k := 2) hp (by decide) (by omega)).pow 4
  norm_num at h2 ⊢
  exact h2

theorem cancel_unit {p : ℕ} {u x y : R p} (hu : IsUnit u) (h : u * x = u * y) :
    x = y :=
  hu.mul_left_inj.mp (by simpa only [mul_comm u x, mul_comm u y] using h)

theorem weighted_inv_eq {p : ℕ} {x y : R p} (hx : IsUnit x) (hy : IsUnit y)
    (h : (p : R p)^3 * x = (p : R p)^3 * y) :
    (p : R p)^3 * x⁻¹ = (p : R p)^3 * y⁻¹ := by
  apply cancel_unit (hx.mul hy)
  calc
    _ = (x * x⁻¹) * ((p : R p)^3 * y) := by ring
    _ = (y * y⁻¹) * ((p : R p)^3 * x) := by
      rw [ZMod.mul_inv_of_unit x hx, ZMod.mul_inv_of_unit y hy, one_mul, one_mul, h]
    _ = _ := by ring

private def H_Z (p : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 (p - 1), (D p / k : ℕ)

private def B_Z (p : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 (p - 1), (p.choose k : ℤ) * (D p / k : ℕ)

private theorem denominator_cleared (p : ℕ) (hp : 0 < p) :
    2 * (a p : ℤ) = (p : ℤ) * (B_Z p - H_Z p) := by
  have hp' : (p - 1) + 1 = p := by omega
  have hfact : p.factorial = p * D p := by
    simpa only [hp', D] using Nat.factorial_succ (p - 1)
  have hremove :
      (∑ k ∈ Icc 1 p, ((p.choose k : ℚ) - 1) / (k : ℚ)) =
        ∑ k ∈ Icc 1 (p - 1), ((p.choose k : ℚ) - 1) / (k : ℚ) := by
    have h := sum_Icc_succ_top (show 1 ≤ (p - 1) + 1 by omega)
      (fun k => ((p.choose k : ℚ) - 1) / (k : ℚ))
    simpa only [hp', Nat.choose_self, Nat.cast_one, sub_self, zero_div, add_zero] using h
  apply Int.cast_injective (α := ℚ)
  simp only [B_Z, H_Z, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_ofNat]
  rw [recurrence_elimination, hremove, hfact, Nat.cast_mul, mul_assoc, mul_sum,
    ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k hk
  obtain ⟨hk1, hkle⟩ := mem_Icc.mp hk
  have hdvd : k ∣ D p := Nat.dvd_factorial hk1 hkle
  have hexact : (D p : ℚ) / (k : ℚ) = ((D p / k : ℕ) : ℚ) := by
    apply (div_eq_iff (by positivity)).2
    rw [mul_comm]
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  calc
    _ = ((p.choose k : ℚ) - 1) * ((D p : ℚ) / (k : ℚ)) := by ring
    _ = _ := by rw [hexact]; ring

private theorem factorial_quotient_cast {p k : ℕ} (hp : p.Prime) (hk : k ∈ Icc 1 (p - 1)) :
    ((D p / k : ℕ) : R p) = (D p : R p) * (k : R p)⁻¹ := by
  obtain ⟨hk1, hkle⟩ := mem_Icc.mp hk
  have hu := index_isUnit hp hk1 (by omega)
  have hdvd : k ∣ D p := Nat.dvd_factorial hk1 hkle
  have he := congrArg (fun n : ℕ => (n : R p)) (Nat.mul_div_cancel' hdvd)
  push_cast at he
  apply cancel_unit hu
  rw [he]
  calc
    _ = (D p : R p) * 1 := by simp
    _ = (D p : R p) * ((k : R p) * (k : R p)⁻¹) := by
      rw [ZMod.mul_inv_of_unit _ hu]
    _ = _ := by ring

theorem modular_identity {p : ℕ} (hp : p.Prime) :
    (2 : R p) * (a p : R p) = (p : R p) * (D p : R p) * (B p - H p) := by
  have hH : (H_Z p : R p) = (D p : R p) * H p := by
    rw [H_Z, Int.cast_sum, H, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [Int.cast_natCast, factorial_quotient_cast hp hk]
  have hB : (B_Z p : R p) = (D p : R p) * B p := by
    rw [B_Z, Int.cast_sum, B, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, factorial_quotient_cast hp hk]
    ring
  have he := congrArg (fun z : ℤ => (z : R p)) (denominator_cleared p hp.pos)
  push_cast at he
  rw [he, hB, hH]
  ring

end Parent279683

namespace Parent279683

open Finset

private def pairIndex (p : ℕ) (even : Bool) (x : ℕ × Fin 2) : ℕ :=
  let k := if even then 2 * x.1 else x.1
  if x.2 = 0 then k else p - k

private theorem pair_bij (p : ℕ) (hp : Odd p) (even : Bool) :
    Set.BijOn (pairIndex p even)
      (↑(Icc 1 ((p - 1) / 2) ×ˢ (univ : Finset (Fin 2))) : Set (ℕ × Fin 2))
      (↑(Icc 1 (p - 1)) : Set ℕ) := by
  obtain ⟨h, rfl⟩ := hp
  have hh : (2 * h + 1 - 1) / 2 = h := by omega
  rw [hh]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, tag⟩ hk
    simp only [mem_coe, mem_product, mem_Icc, mem_univ, and_true] at hk ⊢
    cases even <;> fin_cases tag <;> simp [pairIndex] <;> omega
  · rintro ⟨k, tag⟩ hk ⟨l, tag'⟩ hl heq
    simp only [mem_coe, mem_product, mem_Icc, mem_univ, and_true] at hk hl
    cases even <;> fin_cases tag <;> fin_cases tag' <;>
      simp [pairIndex] at heq <;> simp <;> omega
  · intro j hj
    simp only [mem_coe, mem_Icc] at hj
    cases even
    · by_cases hlo : j ≤ h
      · refine ⟨(j, 0), ?_, by simp [pairIndex]⟩
        simp only [mem_coe, mem_product, mem_Icc, mem_univ, and_true]
        omega
      · refine ⟨(2 * h + 1 - j, 1), ?_, ?_⟩
        · simp only [mem_coe, mem_product, mem_Icc, mem_univ, and_true]
          omega
        · simp [pairIndex]
          omega
    · by_cases he : j % 2 = 0
      · refine ⟨(j / 2, 0), ?_, ?_⟩
        · simp only [mem_coe, mem_product, mem_Icc, mem_univ, and_true]
          omega
        · simp [pairIndex]
          omega
      · refine ⟨((2 * h + 1 - j) / 2, 1), ?_, ?_⟩
        · simp only [mem_coe, mem_product, mem_Icc, mem_univ, and_true]
          omega
        · simp [pairIndex]
          omega

private theorem sum_pair {M : Type*} [AddCommMonoid M] (p : ℕ) (hp : Odd p)
    (even : Bool) (f : ℕ → M) :
    ∑ j ∈ Icc 1 (p - 1), f j =
      ∑ k ∈ Icc 1 ((p - 1) / 2), ∑ tag : Fin 2, f (pairIndex p even (k, tag)) := by
  rw [← sum_product (Icc 1 ((p - 1) / 2)) (univ : Finset (Fin 2))
    (fun x => f (pairIndex p even x))]
  symm
  have h := pair_bij p hp even
  exact sum_bij (fun x _ => pairIndex p even x) (fun _ hx => h.1 hx)
    (fun _ hx _ hy he => h.2.1 hx hy he) (fun _ hy => by
      obtain ⟨x, hx, he⟩ := h.2.2 hy
      exact ⟨x, hx, he⟩) (fun _ _ => rfl)

theorem sum_pair_reflection {M : Type*} [AddCommMonoid M] (p : ℕ) (hp : Odd p)
    (f : ℕ → M) :
    ∑ j ∈ Icc 1 (p - 1), f j =
      ∑ k ∈ Icc 1 ((p - 1) / 2), (f k + f (p - k)) := by
  simpa [Fin.sum_univ_two, pairIndex] using sum_pair p hp false f

theorem sum_pair_even {M : Type*} [AddCommMonoid M] (p : ℕ) (hp : Odd p)
    (f : ℕ → M) :
    ∑ j ∈ Icc 1 (p - 1), f j =
      ∑ k ∈ Icc 1 ((p - 1) / 2), (f (2 * k) + f (p - 2 * k)) := by
  simpa [Fin.sum_univ_two, pairIndex] using sum_pair p hp true f

theorem prod_pair_reflection {M : Type*} [CommMonoid M] (p : ℕ) (hp : Odd p)
    (f : ℕ → M) :
    ∏ j ∈ Icc 1 (p - 1), f j =
      ∏ k ∈ Icc 1 ((p - 1) / 2), (f k * f (p - k)) := by
  have h := pair_bij p hp false
  have hprod : (∏ x ∈ Icc 1 ((p - 1) / 2) ×ˢ (univ : Finset (Fin 2)),
      f (pairIndex p false x)) = ∏ j ∈ Icc 1 (p - 1), f j :=
    prod_bij (fun x _ => pairIndex p false x) (fun _ hx => h.1 hx)
      (fun _ hx _ hy he => h.2.1 hx hy he) (fun _ hy => by
      obtain ⟨x, hx, he⟩ := h.2.2 hy
      exact ⟨x, hx, he⟩) (fun _ _ => rfl)
  simpa [prod_product, Fin.prod_univ_two, pairIndex] using hprod.symm

end Parent279683

namespace Parent279683

theorem weighted_binomial {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    (p : R p)^3 * ((p - 1).choose (k - 1) : R p) = (-1 : R p)^(k - 1) * (p : R p)^3 := by
  have hp' : p - 1 + 1 = p := by have := hp.pos; omega
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      simp
    · have hk1 : 1 ≤ k := by omega
      have hlt : k < p := by omega
      have hk' : k - 1 + 1 = k := by omega
      have hpas := Nat.choose_succ_succ' (p - 1) (k - 1)
      have habs := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
      rw [hp', hk'] at hpas habs
      have hpasR : (p.choose k : R p) =
          ((p - 1).choose (k - 1) : R p) + ((p - 1).choose k : R p) := by
        simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : R p)) hpas
      have habsR : (p : R p) * ((p - 1).choose (k - 1) : R p) =
          (p.choose k : R p) * (k : R p) := by
        simpa only [Nat.cast_mul] using congrArg (fun n : ℕ => (n : R p)) habs
      have hzero : (k : R p) * ((p : R p)^3 * (p.choose k : R p)) = 0 := calc
        _ = (p : R p)^3 * ((p.choose k : R p) * (k : R p)) := by ring
        _ = (p : R p)^4 * ((p - 1).choose (k - 1) : R p) := by rw [← habsR]; ring
        _ = 0 := by rw [prime_pow_four_zero, zero_mul]
      have hcancel : (p : R p)^3 * (p.choose k : R p) = 0 :=
        cancel_unit (index_isUnit hp hk1 hlt) (by simpa only [mul_zero] using hzero)
      rw [hpasR, mul_add] at hcancel
      have hneg : (p : R p)^3 * ((p - 1).choose k : R p) =
          -((p : R p)^3 * ((p - 1).choose (k - 1) : R p)) := by
        linear_combination hcancel
      have hsign : (-1 : R p)^k = -((-1 : R p)^(k - 1)) := calc
        _ = (-1 : R p)^(k - 1 + 1) := congrArg (fun j : ℕ => (-1 : R p)^j) hk'.symm
        _ = _ := by rw [pow_succ, mul_neg_one]
      rw [Nat.succ_sub_one, hneg, ih hk1 hlt, hsign, neg_mul]

end Parent279683

namespace Parent279683

open Finset

def P (p k : ℕ) : R p := (k : R p)⁻¹ + ((p - k : ℕ) : R p)⁻¹

def U (p : ℕ) : R p := ∑ k ∈ Icc 1 ((p - 1) / 2), ((k : R p)⁻¹)^3

theorem half_index_bounds {p k : ℕ} (hk : k ∈ Icc 1 ((p - 1) / 2)) :
    1 ≤ k ∧ 2 * k < p := by
  have := mem_Icc.mp hk
  omega

theorem P_mul_den {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    (k : R p) * ((p - k : ℕ) : R p) * P p k = (p : R p) := by
  have hku := index_isUnit hp hk hkp
  have hru := index_isUnit (k := p - k) hp (by omega) (by omega)
  unfold P
  calc
    _ = ((k : R p) * (k : R p)⁻¹) * ((p - k : ℕ) : R p) +
        (((p - k : ℕ) : R p) * ((p - k : ℕ) : R p)⁻¹) * (k : R p) := by ring
    _ = _ := by
      rw [ZMod.mul_inv_of_unit _ hku, ZMod.mul_inv_of_unit _ hru, one_mul, one_mul,
        Nat.cast_sub hkp.le]
      ring

private theorem pairing_difference {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hkp : 2 * k < p) :
    4 * P p (2 * k) - P p k =
      (p : R p)^2 * ((k : R p) * ((p - 2 * k : ℕ) : R p) * ((p - k : ℕ) : R p))⁻¹ := by
  have hku := index_isUnit hp hk (by omega)
  have hru := index_isUnit (k := p - k) hp (by omega) (by omega)
  have hsu := index_isUnit (k := p - 2 * k) hp (by omega) (by omega)
  have hu := (hku.mul hsu).mul hru
  have hP₁ := P_mul_den hp hk (by omega : k < p)
  have hP₂ := P_mul_den hp (by omega : 1 ≤ 2 * k) hkp
  apply cancel_unit hu
  calc
    _ = (p : R p)^2 := by
      push_cast [Nat.cast_sub hkp.le, Nat.cast_sub (show k ≤ p by omega)] at hP₁ hP₂ ⊢
      linear_combination 2 * ((p : R p) - (k : R p)) * hP₂ -
        ((p : R p) - 2 * (k : R p)) * hP₁
    _ = _ := by
      let d := (k : R p) * ((p - 2 * k : ℕ) : R p) * ((p - k : ℕ) : R p)
      change (p : R p)^2 = d * ((p : R p)^2 * d⁻¹)
      rw [mul_left_comm, ZMod.mul_inv_of_unit _ hu, mul_one]

private theorem harmonic_summand {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk : 1 ≤ k) (hkp : 2 * k < p) :
    2 * (p : R p) * (4 * P p (2 * k) - P p k) = (p : R p)^3 * ((k : R p)⁻¹)^3 := by
  let d := (k : R p) * ((p - 2 * k : ℕ) : R p) * ((p - k : ℕ) : R p)
  let e := (2 : R p) * (k : R p)^3
  have hku := index_isUnit hp hk (by omega)
  have hru := index_isUnit (k := p - k) hp (by omega) (by omega)
  have hsu := index_isUnit (k := p - 2 * k) hp (by omega) (by omega)
  have hdu : IsUnit d := (hku.mul hsu).mul hru
  have h2 := index_isUnit (k := 2) hp (by decide) (by omega)
  have heu : IsUnit e := h2.mul (hku.pow 3)
  have hde : (p : R p)^3 * d = (p : R p)^3 * e := by
    dsimp [d, e]
    push_cast [Nat.cast_sub hkp.le, Nat.cast_sub (show k ≤ p by omega)]
    linear_combination ((k : R p) * (p : R p) - 3 * (k : R p)^2) * prime_pow_four_zero p
  have hinv := weighted_inv_eq hdu heu hde
  rw [pairing_difference hp hk hkp]
  change 2 * (p : R p) * ((p : R p)^2 * d⁻¹) = _
  calc
    _ = 2 * ((p : R p)^3 * d⁻¹) := by ring
    _ = 2 * ((p : R p)^3 * e⁻¹) := by rw [hinv]
    _ = _ := by
      apply cancel_unit heu
      calc
        _ = 2 * (p : R p)^3 * (e * e⁻¹) := by ring
        _ = 2 * (p : R p)^3 := by rw [ZMod.mul_inv_of_unit _ heu, mul_one]
        _ = 2 * (p : R p)^3 * (((k : R p) * (k : R p)⁻¹)^3) := by
          rw [ZMod.mul_inv_of_unit _ hku, one_pow, mul_one]
        _ = _ := by dsimp [e]; ring

theorem harmonic_identity {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    6 * (p : R p) * H p = (p : R p)^3 * U p := by
  have hodd := hp.odd_of_ne_two (by omega)
  have hr : H p = ∑ k ∈ Icc 1 ((p - 1) / 2), P p k :=
    sum_pair_reflection p hodd (fun k => (k : R p)⁻¹)
  have he : H p = ∑ k ∈ Icc 1 ((p - 1) / 2), P p (2 * k) :=
    sum_pair_even p hodd (fun k => (k : R p)⁻¹)
  have hs : (∑ k ∈ Icc 1 ((p - 1) / 2), 2 * (p : R p) * (4 * P p (2 * k) - P p k)) =
      ∑ k ∈ Icc 1 ((p - 1) / 2), (p : R p)^3 * ((k : R p)⁻¹)^3 := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hk1, hkp⟩ := half_index_bounds hk
    exact harmonic_summand hp hp5 hk1 hkp
  simp only [mul_sub, sum_sub_distrib, ← mul_sum, ← he, ← hr] at hs
  unfold U
  linear_combination hs

end Parent279683

namespace Parent279683

open Finset

private theorem B_paired {p : ℕ} (hp : Odd p) :
    B p = ∑ k ∈ Icc 1 ((p - 1) / 2), (p.choose (2 * k) : R p) * P p (2 * k) := by
  calc
    B p = ∑ k ∈ Icc 1 ((p - 1) / 2),
        ((p.choose (2 * k) : R p) * ((2 * k : ℕ) : R p)⁻¹ +
          (p.choose (p - 2 * k) : R p) * ((p - 2 * k : ℕ) : R p)⁻¹) :=
      sum_pair_even p hp (fun j => (p.choose j : R p) * (j : R p)⁻¹)
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      rw [Nat.choose_symm (half_index_bounds hk).2.le, P, mul_add]

private theorem binomial_summand {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : 2 * k < p) :
    8 * (p : R p) * ((p.choose (2 * k) : R p) * P p (2 * k)) =
      (p : R p)^3 * ((k : R p)⁻¹)^3 := by
  let u := ((2 * k : ℕ) : R p)
  let v := ((p - 2 * k : ℕ) : R p)
  let d := u^2 * v
  let e := u^2 * (-u)
  let c := (p.choose (2 * k) : R p)
  let b := ((p - 1).choose (2 * k - 1) : R p)
  have hku := index_isUnit hp hk (by omega)
  have hu : IsUnit u := index_isUnit hp (by omega) hkp
  have hv : IsUnit v := index_isUnit hp (by omega) (by omega)
  have hdu : IsUnit d := (hu.pow 2).mul hv
  have heu : IsUnit e := (hu.pow 2).mul hu.neg
  have hp' : p - 1 + 1 = p := by omega
  have h2k : 2 * k - 1 + 1 = 2 * k := by omega
  have habs := Nat.add_one_mul_choose_eq (p - 1) (2 * k - 1)
  rw [hp', h2k] at habs
  have ha : (p : R p) * b = c * u := by
    simpa only [b, c, u, Nat.cast_mul] using congrArg (fun n : ℕ => (n : R p)) habs
  have hP : u * v * P p (2 * k) = (p : R p) :=
    P_mul_den hp (by omega) hkp
  have hterm : (p : R p) * (c * P p (2 * k)) = (p : R p)^3 * b * d⁻¹ := by
    apply cancel_unit hdu
    calc
      _ = (p : R p) * u * c * (u * v * P p (2 * k)) := by dsimp [d]; ring
      _ = (p : R p)^2 * (c * u) := by rw [hP]; ring
      _ = (p : R p)^3 * b := by rw [← ha]; ring
      _ = ((p : R p)^3 * b) * (d * d⁻¹) := by rw [ZMod.mul_inv_of_unit _ hdu, mul_one]
      _ = _ := by ring
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  have hw : (p : R p)^3 * b = -((p : R p)^3) := by
    simpa only [hodd.neg_one_pow, neg_one_mul] using
      weighted_binomial hp (by omega : 1 ≤ 2 * k) hkp
  have hv_eq : v = (p : R p) - u := Nat.cast_sub hkp.le
  have hde : (p : R p)^3 * d = (p : R p)^3 * e := by
    dsimp only [d, e]
    rw [hv_eq]
    linear_combination u^2 * prime_pow_four_zero p
  have hinv := weighted_inv_eq hdu heu hde
  calc
    _ = 8 * ((p : R p) * (c * P p (2 * k))) := by ring
    _ = -8 * ((p : R p)^3 * d⁻¹) := by rw [hterm, hw]; ring
    _ = -8 * ((p : R p)^3 * e⁻¹) := by rw [hinv]
    _ = _ := by
      apply cancel_unit heu
      calc
        _ = -8 * (p : R p)^3 * (e * e⁻¹) := by ring
        _ = -8 * (p : R p)^3 := by rw [ZMod.mul_inv_of_unit _ heu, mul_one]
        _ = -8 * (p : R p)^3 * (((k : R p) * (k : R p)⁻¹)^3) := by
          rw [ZMod.mul_inv_of_unit _ hku, one_pow, mul_one]
        _ = _ := by dsimp [e, u]; push_cast; ring

theorem binomial_identity {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    8 * (p : R p) * B p = (p : R p)^3 * U p := by
  rw [B_paired (hp.odd_of_ne_two (by omega)), U, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hk1, hkp⟩ := half_index_bounds hk
  exact binomial_summand hp hk1 hkp

end Parent279683

namespace Parent279683

theorem weighted_sums_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    8 * (p : R p) * B p = 6 * (p : R p) * H p :=
  (binomial_identity hp hp5).trans (harmonic_identity hp hp5).symm

end Parent279683

namespace Parent279683

open Finset

theorem choose_prod {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : m ≤ p - 1) :
    ((p + m).choose m : R p) =
      ∏ k ∈ Icc 1 m, (1 + (p : R p) * (k : R p)⁻¹) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt : m + 1 < p := by omega
    have hu := index_isUnit (k := m + 1) hp (by omega) hlt
    have habs := Nat.add_one_mul_choose_eq (p + m) m
    have ha : ((m + 1 : ℕ) : R p) * ((p + (m + 1)).choose (m + 1) : R p) =
        ((p : R p) + ((m + 1 : ℕ) : R p)) * ((p + m).choose m : R p) := by
      rw [show p + (m + 1) = p + m + 1 by omega]
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_assoc, mul_comm] using
        (congrArg (fun n : ℕ => (n : R p)) habs).symm
    rw [prod_Icc_succ_top (by omega : 1 ≤ m + 1), ← ih (by omega)]
    apply cancel_unit hu
    rw [ha]
    linear_combination -((p : R p) * ((p + m).choose m : R p)) *
      ZMod.mul_inv_of_unit _ hu

theorem choose_top_prod {p : ℕ} (hp : p.Prime) :
    ((2 * p - 1).choose (p - 1) : R p) =
      ∏ k ∈ Icc 1 (p - 1), (1 + (p : R p) * (k : R p)⁻¹) := by
  have hp0 := hp.pos
  simpa only [show p + (p - 1) = 2 * p - 1 by omega] using
    choose_prod hp (p - 1) le_rfl

end Parent279683

namespace Parent279683

open Finset

private theorem P_eq_inv_den {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    P p k = (p : R p) * ((k : R p) * ((p - k : ℕ) : R p))⁻¹ := by
  let d := (k : R p) * ((p - k : ℕ) : R p)
  have hu : IsUnit d := (index_isUnit hp hk hkp).mul
    (index_isUnit (k := p - k) hp (by omega) (by omega))
  apply cancel_unit hu
  change d * P p k = d * ((p : R p) * d⁻¹)
  rw [show d * P p k = (p : R p) from P_mul_den hp hk hkp,
    mul_left_comm, ZMod.mul_inv_of_unit _ hu, mul_one]

theorem paired_factor {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    (1 + (p : R p) * (k : R p)⁻¹) * (1 + (p : R p) * ((p - k : ℕ) : R p)⁻¹) =
      1 + 2 * (p : R p) * P p k := by
  have hku := index_isUnit hp hk hkp
  have hru := index_isUnit (k := p - k) hp (by omega) (by omega)
  have hinv : ((k : R p) * ((p - k : ℕ) : R p))⁻¹ =
      (k : R p)⁻¹ * ((p - k : ℕ) : R p)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc
      _ = ((k : R p) * (k : R p)⁻¹) *
          (((p - k : ℕ) : R p) * ((p - k : ℕ) : R p)⁻¹) := by ring
      _ = 1 := by rw [ZMod.mul_inv_of_unit _ hku, ZMod.mul_inv_of_unit _ hru, mul_one]
  have hP := P_eq_inv_den hp hk hkp
  rw [hinv] at hP
  calc
    _ = 1 + (p : R p) * P p k +
        (p : R p)^2 * ((k : R p)⁻¹ * ((p - k : ℕ) : R p)⁻¹) := by unfold P; ring
    _ = _ := by linear_combination -(p : R p) * hP

theorem prod_square_zero {ι : Type*} (p : ℕ) (s : Finset ι) (f : ι → R p) :
    ∏ j ∈ s, (1 + (p : R p)^2 * f j) =
      1 + (p : R p)^2 * (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, ih]
    linear_combination (f j * ∑ k ∈ s, f k) * prime_pow_four_zero p

theorem choose_sub_one_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((2 * p - 1).choose (p - 1) : R p) - 1 = 2 * (p : R p) * H p := by
  have hodd := hp.odd_of_ne_two (by omega)
  let f : ℕ → R p := fun k => 2 * ((k : R p) * ((p - k : ℕ) : R p))⁻¹
  have hterm (k : ℕ) (hk : k ∈ Icc 1 ((p - 1) / 2)) :
      2 * (p : R p) * P p k = (p : R p)^2 * f k := by
    obtain ⟨hk1, hkp⟩ := half_index_bounds hk
    rw [P_eq_inv_den hp hk1 (by omega : k < p)]
    dsimp [f]
    ring
  have hfactor (k : ℕ) (hk : k ∈ Icc 1 ((p - 1) / 2)) :
      (1 + (p : R p) * (k : R p)⁻¹) * (1 + (p : R p) * ((p - k : ℕ) : R p)⁻¹) =
      1 + (p : R p)^2 * f k := by
    obtain ⟨hk1, hkp⟩ := half_index_bounds hk
    rw [paired_factor hp hk1 (by omega : k < p), hterm k hk]
  have hH : H p = ∑ k ∈ Icc 1 ((p - 1) / 2), P p k :=
    sum_pair_reflection p hodd (fun k => (k : R p)⁻¹)
  have hsum : (p : R p)^2 * (∑ k ∈ Icc 1 ((p - 1) / 2), f k) = 2 * (p : R p) * H p := by
    rw [hH, mul_sum, mul_sum]
    exact sum_congr rfl (fun k hk => (hterm k hk).symm)
  rw [choose_top_prod hp, prod_pair_reflection p hodd,
    prod_congr rfl hfactor, prod_square_zero p _ f, hsum]
  ring

end Parent279683

namespace Parent279683

open OMA.S_oeis_a279683_c2

theorem stronger_congruence {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    16 * (a p : R p) =
      -(D p : R p) * (((2 * p - 1).choose (p - 1) : R p) - 1) := by
  calc
    _ = 8 * (2 * (a p : R p)) := by ring
    _ = (D p : R p) * (8 * (p : R p) * B p - 8 * (p : R p) * H p) := by
      rw [modular_identity hp]
      ring
    _ = -(D p : R p) * (2 * (p : R p) * H p) := by
      rw [weighted_sums_eq hp hp5]
      ring
    _ = _ := by rw [choose_sub_one_eq hp hp5]

theorem cast_zero_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (a p : R p) = 0 ↔ ((2 * p - 1).choose (p - 1) : R p) = 1 := by
  have h := stronger_congruence hp hp5
  constructor
  · intro ha
    apply sub_eq_zero.mp
    apply cancel_unit (D_isUnit hp).neg
    simpa only [ha, mul_zero] using h.symm
  · intro hc
    apply cancel_unit (sixteen_isUnit hp hp5)
    simpa only [hc, sub_self, mul_zero] using h

end Parent279683

theorem Parent279683.parent_main : ∀ p : ℕ, p.Prime →
    (p^4 ∣ OMA.S_oeis_a279683_c2.a p ↔
      Nat.choose (2*p-1) (p-1) ≡ 1 [MOD p^4]) := by
  intro p hp
  by_cases hp5 : 5 ≤ p
  · rw [← ZMod.natCast_eq_zero_iff (OMA.S_oeis_a279683_c2.a p) (p^4),
      ← ZMod.natCast_eq_natCast_iff ((2*p-1).choose (p-1)) 1 (p^4), Nat.cast_one]
    exact Parent279683.cast_zero_iff hp hp5
  · have h2 := hp.two_le
    have h4 : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl <;> decide +kernel

namespace Count279683

open Finset OMA.S_oeis_a279683_c2

/-- Cost of entry `x` given the set `A` of entries before it. -/
def costF (A : Finset ℕ) (x : ℕ) : ℕ :=
  if ∃ b ∈ A, x < b then 2 ^ (A.filter (· < x)).card else 0

/-- The potential: the sum of the costs of all entries. -/
def phi (A : Finset ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => costF A x + phi (insert x A) xs

theorem phi_append (A : Finset ℕ) (L1 L2 : List ℕ) :
    phi A (L1 ++ L2) = phi A L1 + phi (A ∪ L1.toFinset) L2 := by
  induction L1 generalizing A with
  | nil => simp [phi]
  | cons x L ih =>
    simp only [List.cons_append, phi, ih]
    have : insert x A ∪ L.toFinset = A ∪ (x :: L).toFinset := by
      ext z; simp
    rw [this]; ring

theorem phi_zero (Q : List ℕ) (hQ : Q.Pairwise (· < ·)) (A : Finset ℕ)
    (hA : ∀ b ∈ A, ∀ q ∈ Q, b < q) : phi A Q = 0 := by
  induction Q generalizing A with
  | nil => rfl
  | cons q Q ih =>
    rw [List.pairwise_cons] at hQ
    have h1 : costF A q = 0 := by
      unfold costF
      rw [if_neg]
      rintro ⟨b, hb, hqb⟩
      exact absurd (hA b hb q (by simp)) (by omega)
    rw [phi, h1, ih hQ.2]
    intro b hb r hr
    rw [Finset.mem_insert] at hb
    rcases hb with rfl | hb
    · exact hQ.1 r hr
    · exact hA b hb r (by simp [hr])

theorem phi_pull (y : ℕ) (Q : List ℕ) (hQ : Q.Pairwise (· < ·)) (hy : y ∉ Q) (A : Finset ℕ)
    (hA : ∀ b ∈ A, ∀ q ∈ Q, b < q) :
    phi (insert y A) Q + 2 ^ A.card = 2 ^ (A.card + Q.countP (· < y)) := by
  induction Q generalizing A with
  | nil => simp [phi]
  | cons q Q ih =>
    rw [List.pairwise_cons] at hQ
    have hqA : q ∉ A := fun h => absurd (hA q h q (by simp)) (lt_irrefl q)
    have hA' : ∀ b ∈ insert q A, ∀ r ∈ Q, b < r := by
      intro b hb r hr
      rw [Finset.mem_insert] at hb
      rcases hb with rfl | hb
      · exact hQ.1 r hr
      · exact hA b hb r (by simp [hr])
    have hyQ : y ∉ Q := fun h => hy (by simp [h])
    have IH := ih hQ.2 hyQ (insert q A) hA'
    rw [Finset.card_insert_of_notMem hqA, Finset.insert_comm] at IH
    have hyq : y ≠ q := fun h => hy (by simp [h])
    rw [phi, List.countP_cons]
    rcases Nat.lt_or_gt_of_ne hyq with h | h
    · -- q > y : cost zero, and no entry of Q is below y
      have hc : costF (insert y A) q = 0 := by
        unfold costF
        rw [if_neg]
        rintro ⟨b, hb, hqb⟩
        rw [Finset.mem_insert] at hb
        rcases hb with rfl | hb
        · omega
        · exact absurd (hA b hb q (by simp)) (by omega)
      have h0 : Q.countP (· < y) = 0 := by
        rw [List.countP_eq_zero]
        intro r hr
        have := hQ.1 r hr
        simp only [decide_eq_true_eq]; omega
      rw [h0] at IH
      simp only [hc, h0, decide_eq_true_eq]
      rw [if_neg (by omega)]
      rw [pow_succ] at IH
      simp only [Nat.add_zero] at IH ⊢
      omega
    · -- q < y
      have hc : costF (insert y A) q = 2 ^ A.card := by
        unfold costF
        rw [if_pos ⟨y, Finset.mem_insert_self _ _, h⟩]
        congr 1
        rw [Finset.filter_insert, if_neg (by omega)]
        rw [Finset.filter_true_of_mem (fun b hb => hA b hb q (by simp))]
      simp only [hc, decide_eq_true_eq]
      rw [if_pos h]
      rw [show A.card + 1 + Q.countP (· < y) = A.card + (Q.countP (· < y) + 1) by ring] at IH
      rw [pow_succ] at IH
      omega

theorem pull_none_iff (l : List ℕ) : pull l = none ↔ l.IsChain (· ≤ ·) := by
  induction l with
  | nil => simp [pull]
  | cons x t ih =>
    cases t with
    | nil => simp [pull]
    | cons y t =>
      rw [pull, List.isChain_cons_cons]
      by_cases h : y < x
      · simp [h]
      · simp [h, ← ih]; omega

theorem sorted_of_pull (l : List ℕ) (h : pull l = none) (hn : l.Nodup) :
    l.Pairwise (· < ·) := by
  rw [pull_none_iff, List.isChain_iff_pairwise] at h
  exact (h.and hn).imp fun h' => lt_of_le_of_ne h'.1 h'.2

theorem pull_spec (l : List ℕ) (y : ℕ) (r : List ℕ) (h : pull l = some (y, r)) :
    ∃ Q t, l = Q ++ y :: t ∧ r = Q ++ t ∧ pull Q = none ∧ ∃ x ∈ Q, y < x := by
  induction l generalizing y r with
  | nil => simp [pull] at h
  | cons x t ih =>
    cases t with
    | nil => simp [pull] at h
    | cons y' t =>
      rw [pull] at h
      by_cases hy : y' < x
      · rw [if_pos hy] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[x], t, rfl, rfl, rfl, x, by simp, hy⟩
      · rw [if_neg hy] at h
        cases hp : pull (y' :: t) with
        | none => rw [hp] at h; simp at h
        | some p =>
          rw [hp] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨Q, t', h1, h2, h3, x', hx', hlt⟩ := ih p.1 p.2 hp
          refine ⟨x :: Q, t', by rw [h1]; rfl, by rw [h2]; rfl, ?_, x', by simp [hx'], hlt⟩
          cases Q with
          | nil => simp at hx'
          | cons q Q =>
            simp only [List.cons_append, List.cons.injEq] at h1
            obtain ⟨rfl, -⟩ := h1
            rw [pull, if_neg hy, h3]; rfl

theorem phi_step (l : List ℕ) (hn : l.Nodup) (y : ℕ) (r : List ℕ) (h : pull l = some (y, r)) :
    phi ∅ l = phi ∅ (y :: r) + 1 := by
  obtain ⟨Q, t, rfl, rfl, hQ, x, hx, hlt⟩ := pull_spec l y r h
  have hQn : Q.Nodup := (List.nodup_append.mp hn).1
  have hyQ : y ∉ Q := by
    intro hy
    have := (List.nodup_append.mp hn).2.2 y hy y (by simp)
    exact this rfl
  have hs := sorted_of_pull Q hQ hQn
  have hz := phi_zero Q hs ∅ (by simp)
  have hp := phi_pull y Q hs hyQ ∅ (by simp)
  have hcost : costF Q.toFinset y = 2 ^ Q.countP (· < y) := by
    unfold costF
    rw [if_pos ⟨x, by simpa using hx, hlt⟩]
    congr 1
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hQn.filter _)]
    rw [List.toFinset_filter]; simp
  rw [phi_append, hz, phi, phi, phi_append, show costF ∅ y = 0 by simp [costF]]
  simp only [Finset.card_empty, zero_add, pow_zero] at hp
  rw [Finset.empty_union, hcost]
  have : insert y Q.toFinset = insert y ∅ ∪ Q.toFinset := by ext z; simp
  rw [this]
  omega

theorem mtf_nodup (l : List ℕ) (hn : l.Nodup) : (mtfStep l).Nodup := by
  unfold mtfStep
  cases hp : pull l with
  | none => exact hn
  | some p =>
    obtain ⟨Q, t, rfl, h2, -, -⟩ := pull_spec l p.1 p.2 hp
    simp only
    rw [h2]
    exact (List.perm_middle.nodup_iff).mp hn

theorem iter_iff (k : ℕ) : ∀ l : List ℕ, l.Nodup →
    (pull (mtfStep^[k] l) = none ↔ phi ∅ l ≤ k) := by
  induction k with
  | zero =>
    intro l hn
    simp only [Function.iterate_zero, id, Nat.le_zero]
    cases hp : pull l with
    | none => simp [phi_zero l (sorted_of_pull l hp hn) ∅ (by simp)]
    | some p => simp [phi_step l hn p.1 p.2 hp]
  | succ k ih =>
    intro l hn
    rw [Function.iterate_succ_apply, ih _ (mtf_nodup l hn)]
    cases hp : pull l with
    | none =>
      have : mtfStep l = l := by unfold mtfStep; rw [hp]
      rw [this, phi_zero l (sorted_of_pull l hp hn) ∅ (by simp)]
      omega
    | some p =>
      have : mtfStep l = p.1 :: p.2 := by unfold mtfStep; rw [hp]
      rw [this, phi_step l hn p.1 p.2 hp]
      omega

theorem moves_eq (l : List ℕ) (hn : l.Nodup) : moves l = phi ∅ l := by
  unfold moves
  apply le_antisymm
  · apply Nat.sInf_le
    show pull _ = none
    exact (iter_iff _ l hn).mpr le_rfl
  · have hne : ({k | pull (mtfStep^[k] l) = none} : Set ℕ).Nonempty :=
      ⟨phi ∅ l, (iter_iff _ l hn).mpr le_rfl⟩
    exact (iter_iff _ l hn).mp (Nat.sInf_mem hne)

/-- Sum of `2^rank` over a finite set. -/
theorem sum_rank (S : Finset ℕ) : (∑ v ∈ S, 2 ^ (S.filter (· < v)).card) + 1 = 2 ^ S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert b s hb ih =>
    have hbs : b ∉ s := fun h => lt_irrefl b (hb b h)
    rw [Finset.sum_insert hbs, Finset.card_insert_of_notMem hbs]
    have h1 : ∀ v ∈ s, (insert b s).filter (· < v) = s.filter (· < v) := by
      intro v hv
      rw [Finset.filter_insert, if_neg (by have := hb v hv; omega)]
    rw [Finset.sum_congr rfl (fun v hv => by rw [h1 v hv])]
    rw [Finset.filter_insert, if_neg (lt_irrefl b),
      Finset.filter_true_of_mem (fun v hv => hb v hv), pow_succ]
    omega

theorem sum_cost (S : Finset ℕ) : (∑ v ∈ S, costF (S.erase v) v) + 1 = 2 ^ (S.card - 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert b s hb _ =>
    have hbs : b ∉ s := fun h => lt_irrefl b (hb b h)
    rw [Finset.sum_insert hbs, Finset.card_insert_of_notMem hbs, Nat.add_sub_cancel,
      Finset.erase_insert hbs]
    have h0 : costF s b = 0 := by
      unfold costF
      rw [if_neg]
      rintro ⟨c, hc, hbc⟩
      have := hb c hc
      omega
    have h1 : ∀ v ∈ s, costF ((insert b s).erase v) v = 2 ^ (s.filter (· < v)).card := by
      intro v hv
      have hvb : v < b := hb v hv
      unfold costF
      rw [if_pos ⟨b, by simp [Finset.mem_erase]; omega, hvb⟩]
      congr 2
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨⟨-, rfl | hz⟩, hzv⟩
        · omega
        · exact ⟨hz, hzv⟩
      · rintro ⟨hz, hzv⟩
        exact ⟨⟨by omega, Or.inr hz⟩, hzv⟩
    rw [h0, zero_add, Finset.sum_congr rfl h1]
    exact sum_rank s

theorem perms_eq (s : List ℕ) (hne : s ≠ []) :
    s.permutations.toFinset =
      s.toFinset.biUnion (fun v => (s.erase v).permutations.toFinset.image (· ++ [v])) := by
  ext w
  simp only [List.mem_toFinset, List.mem_permutations, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · intro hw
    have hwne : w ≠ [] := by
      intro h; subst h; exact hne (List.Perm.nil_eq hw).symm
    refine ⟨w.getLast hwne, hw.mem_iff.mp (List.getLast_mem hwne), w.dropLast, ?_,
      List.dropLast_append_getLast hwne⟩
    have e := List.dropLast_append_getLast hwne
    have h1 : List.Perm w (w.getLast hwne :: w.dropLast) := by
      conv_lhs => rw [← e]
      exact List.perm_append_singleton _ _
    have h2 := List.perm_cons_erase (hw.mem_iff.mp (List.getLast_mem hwne))
    exact (List.perm_cons _).mp (h1.symm.trans (hw.trans h2))
  · rintro ⟨v, hv, u, hu, rfl⟩
    exact (List.perm_append_singleton _ _).trans
      (((List.perm_cons _).mpr hu).trans (List.perm_cons_erase hv).symm)

theorem total_gen (m : ℕ) : ∀ s : List ℕ, s.Nodup → s.length = m →
    (s.permutations.map (phi ∅)).sum = a m := by
  induction m with
  | zero =>
    intro s _ hl
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp [phi, a]
  | succ m ih =>
    intro s hs hl
    have hne : s ≠ [] := by rintro rfl; simp at hl
    rw [← List.sum_toFinset _ (List.nodup_permutations s hs), perms_eq s hne]
    rw [Finset.sum_biUnion]
    · have inner : ∀ v ∈ s.toFinset,
          (∑ w ∈ (s.erase v).permutations.toFinset.image (· ++ [v]), phi ∅ w) =
            a m + m.factorial * costF (s.toFinset.erase v) v := by
        intro v hv
        rw [List.mem_toFinset] at hv
        have hen : (s.erase v).Nodup := hs.erase v
        have hel : (s.erase v).length = m := by
          rw [List.length_erase_of_mem hv, hl]; rfl
        rw [Finset.sum_image (fun x _ y _ h => List.append_cancel_right h)]
        have hc : ∀ u ∈ (s.erase v).permutations.toFinset,
            phi ∅ (u ++ [v]) = phi ∅ u + costF (s.toFinset.erase v) v := by
          intro u hu
          rw [List.mem_toFinset, List.mem_permutations] at hu
          rw [phi_append, phi, phi, Finset.empty_union, add_zero]
          congr 2
          ext z
          rw [List.mem_toFinset, hu.mem_iff, hs.mem_erase_iff, Finset.mem_erase, List.mem_toFinset]
        rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_const,
          List.sum_toFinset _ (List.nodup_permutations _ hen), ih _ hen hel,
          List.toFinset_card_of_nodup (List.nodup_permutations _ hen),
          List.length_permutations, hel, smul_eq_mul]
      rw [Finset.sum_congr rfl inner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        smul_eq_mul, List.toFinset_card_of_nodup hs, hl]
      have hsc := sum_cost s.toFinset
      rw [List.toFinset_card_of_nodup hs, hl, Nat.add_sub_cancel] at hsc
      rw [a]
      have : (∑ i ∈ s.toFinset, costF (s.toFinset.erase i) i) = 2 ^ m - 1 := by omega
      rw [this]; ring
    · intro v _ v' _ hvv'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw hw'
      simp only [Finset.mem_image] at hw hw'
      obtain ⟨u, -, rfl⟩ := hw
      obtain ⟨u', -, h⟩ := hw'
      have := congrArg List.getLast? h
      simp at this
      exact hvv' this.symm

theorem count_part (n : ℕ) : total n = a n := by
  unfold total
  rw [List.map_congr_left (fun l hl => moves_eq l
    ((List.mem_permutations.mp hl).nodup_iff.mpr (List.nodup_range)))]
  exact total_gen n _ List.nodup_range List.length_range

end Count279683

theorem OMA.solution : type_of% @OMA.S_oeis_a279683_c2.main :=
  ⟨Count279683.count_part, Parent279683.parent_main⟩
