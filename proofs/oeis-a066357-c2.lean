import OMAStatements.S_oeis_a066357_c2
import Mathlib

/-
Route. The 2-adic valuation claim is the parent's proof (first Lean proof by Robert Beathard, pull
request 10635, as revised by colorcatalyst, Andrew Matteson, Anton Alisov and pankovpv; the merged
version), copied into the namespace Parent below. The count: a Dyck word of semilength m + 1 is
nest q + r for a unique pair (q, r) of semilengths i and m - i (Mathlib's first-return decomposition),
so the good words of semilength m + 1 number the sum over even i + 1 of catalan i times the good words
of semilength m - i. Hence none have odd semilength, and s n = G (2 n) satisfies
s (n + 1) = Sum_k catalan (2k + 1) s (n - k). The even and odd parts E, P of the Catalan series
satisfy E = 1 + 2XEP and P = E^2 + XP^2 (splitting the Catalan recurrence by parity), so the series
of 4^n catalan n equals E^2 (both solve F = 1 + 4XF^2, and power series over the integers have no zero
divisors), and S (1 - XP) = 1 = (P + 2E - 2E^2)(1 - XP).
-/


/-!
Clément Garrot's argument for OEIS A066357.
First Lean proof: @treybeathard-jpg in #10635.
Previous revisions: @colorcatalyst and @matteson.
-/

namespace OMA.P_oeis_a066357_c2.Parent
open Nat OMA.S_oeis_a066357_c2

private def od : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * od n

private lemma fs (n : ℕ) : (2 * n)! = 2 ^ n * n ! * od n ∧ Odd (od n) := by
  induction n with
  | zero => exact ⟨rfl, by decide⟩
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, factorial_succ, factorial_succ, ih.1]
    simp only [od, factorial_succ, pow_succ']
    exact ⟨by ring, (odd_two_mul_add_one n).mul ih.2⟩

private theorem parent_conj : ∀ n : ℕ,
    a n ≠ 0 ∧ (a n).natAbs.factorization 2 = (catalan n).factorization 2 := fun n => by
  have cmf (m : ℕ) : m.centralBinom * m ! = 2 ^ m * od m := by
    have h := choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega, ← centralBinom_eq_two_mul_choose, (fs m).1] at h
    exact Nat.eq_of_mul_eq_mul_right (factorial_pos m) (by linarith)
  have h1 : (n + 1) * (catalan (2 * n + 1) + 2 * catalan (2 * n)) = 3 * (2 * n).centralBinom :=
    Nat.eq_of_mul_eq_mul_left (show 0 < 2 * (2 * n + 1) by omega) (by
      linear_combination (2 * n + 1) * succ_mul_catalan_eq_centralBinom (2 * n + 1) +
        succ_mul_centralBinom_succ (2 * n) + 4 * (n + 1) * succ_mul_catalan_eq_centralBinom (2 * n))
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 : (2 * n).centralBinom * od n ^ 2 = n.centralBinom * od (2 * n) := by
    have h := cmf (2 * n); rw [(fs n).1] at h
    exact Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ n * factorial n by positivity) (by
      linear_combination od n * h - 2 ^ n * od (2 * n) * cmf n)
  let d : ℤ := od n; let e : ℤ := od (2 * n); let t := 3 * e - 2 ^ (2 * n + 1) * d ^ 2
  have ht : Odd t := by simp [t, parity_simps]; exact (by decide : Odd (3 : ℤ)).mul (fs (2 * n)).2.natCast
  have hc : (catalan n : ℤ) ≠ 0 := by exact_mod_cast (show catalan n ≠ 0 from fun h => by simp [h, (Nat.centralBinom_pos n).ne] at h2)
  have heq : a n * d ^ 2 = catalan n * t := by
    apply mul_left_cancel₀ (show (n : ℤ) + 1 ≠ 0 by omega)
    dsimp [a, d, e, t]; zify at h1 h2 h3
    linear_combination (od n : ℤ) ^ 2 * h1 + 3 * h3 - 3 * (od (2 * n) : ℤ) * h2
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have ha : a n ≠ 0 := fun h => mul_ne_zero hc ht0 (by simpa [h] using heq.symm)
  have fmo (x y : ℤ) (hx : x ≠ 0) (hy : Odd y) : (x * y).natAbs.factorization 2 = x.natAbs.factorization 2 := by
    have hya := Int.natAbs_odd.2 hy
    simp [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.2 hx) hya.pos.ne', Nat.factorization_eq_zero_of_not_dvd hya.not_two_dvd_nat]
  refine ⟨ha, ?_⟩
  have h := congrArg (fun x : ℤ => x.natAbs.factorization 2) heq
  rw [fmo _ _ ha (fs n).2.natCast.pow, fmo _ _ hc ht, Int.natAbs_natCast] at h; exact h

end OMA.P_oeis_a066357_c2.Parent


namespace OMA.P_oeis_a066357_c2
open PowerSeries Finset OMA.S_oeis_a066357_c2

lemma sum_range_two_mul (f : ℕ → ℤ) (N : ℕ) :
    ∑ k ∈ range (2 * N), f k = ∑ i ∈ range N, (f (2 * i) + f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

def c (n : ℕ) : ℤ := (catalan n : ℤ)

lemma c_succ (n : ℕ) : c (n + 1) = ∑ k ∈ range (n + 1), c k * c (n - k) := by
  unfold c
  rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rfl

noncomputable def E : PowerSeries ℤ := mk (fun n => c (2 * n))
noncomputable def P : PowerSeries ℤ := mk (fun n => c (2 * n + 1))
noncomputable def Q : PowerSeries ℤ := mk (fun n => 4 ^ n * c n)

lemma coeff_mul_range (f g : PowerSeries ℤ) (n : ℕ) :
    coeff n (f * g) = ∑ k ∈ range (n + 1), coeff k f * coeff (n - k) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma hE : E = 1 + X * (C (2 : ℤ) * (E * P)) := by
  ext n
  rcases n with _ | m
  · simp [E, c]
  · rw [map_add, coeff_one, if_neg (by omega), coeff_succ_X_mul, coeff_C_mul, coeff_mul_range,
      zero_add]
    simp only [E, P, coeff_mk]
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, c_succ,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_two_mul
      (fun k => c k * c (2 * m + 1 - k)) (m + 1), sum_add_distrib]
    have h2 : ∑ i ∈ range (m + 1), c (2 * i + 1) * c (2 * m + 1 - (2 * i + 1)) =
        ∑ i ∈ range (m + 1), c (2 * i) * c (2 * (m - i) + 1) := by
      rw [← Finset.sum_range_reflect]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [mul_comm]
      congr 2 <;> omega
    have h1 : ∑ i ∈ range (m + 1), c (2 * i) * c (2 * m + 1 - 2 * i) =
        ∑ i ∈ range (m + 1), c (2 * i) * c (2 * (m - i) + 1) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      congr 2; omega
    rw [h1, h2]
    simp only [← two_mul]

lemma hP : P = E * E + X * (P * P) := by
  ext n
  rcases n with _ | m
  · simp [E, P, c]
  · rw [map_add, coeff_succ_X_mul, coeff_mul_range, coeff_mul_range]
    simp only [E, P, coeff_mk]
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, c_succ, sum_range_succ,
      show 2 * m + 2 = 2 * (m + 1) by ring, sum_range_two_mul
      (fun k => c k * c (2 * (m + 1) - k)) (m + 1), sum_add_distrib, sum_range_succ
      (fun k => c (2 * k) * c (2 * (m + 1 - k)))]
    have h1 : ∑ i ∈ range (m + 1), c (2 * i) * c (2 * (m + 1) - 2 * i) =
        ∑ i ∈ range (m + 1), c (2 * i) * c (2 * (m + 1 - i)) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      congr 2; omega
    have h2 : ∑ i ∈ range (m + 1), c (2 * i + 1) * c (2 * (m + 1) - (2 * i + 1)) =
        ∑ i ∈ range (m + 1), c (2 * i + 1) * c (2 * (m - i) + 1) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      congr 2; omega
    rw [h1, h2]
    simp only [Nat.sub_self, Nat.sub_zero, mul_zero]
    ring

lemma hQ : Q = 1 + X * (C (4 : ℤ) * (Q * Q)) := by
  ext n
  rcases n with _ | m
  · simp [Q, c]
  · rw [map_add, coeff_one, if_neg (by omega), coeff_succ_X_mul, coeff_C_mul, coeff_mul_range,
      zero_add]
    simp only [Q, coeff_mk]
    rw [c_succ, mul_sum, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have : 4 ^ (m + 1) = (4 : ℤ) * (4 ^ i * 4 ^ (m - i)) := by
      rw [← pow_add, show i + (m - i) = m by omega, pow_succ]; ring
    rw [this]; ring

lemma two_eq : (C (2 : ℤ) : PowerSeries ℤ) = 2 := map_ofNat (PowerSeries.C : ℤ →+* PowerSeries ℤ) 2
lemma four_eq : (C (4 : ℤ) : PowerSeries ℤ) = 4 := map_ofNat (PowerSeries.C : ℤ →+* PowerSeries ℤ) 4

lemma Q_eq : Q = E ^ 2 := by
  have h1 : E = 1 + 2 * X * E * P := by
    have h := hE; rw [two_eq] at h; conv_lhs => rw [h]
    ring
  have h2 := hP
  have h3 : Q = 1 + 4 * X * Q ^ 2 := by
    have h := hQ; rw [four_eq] at h; conv_lhs => rw [h]
    ring
  have h4 : E ^ 2 = 1 + 4 * X * E ^ 4 := by
    linear_combination (-2 * E * P * X + E + 1) * h1 + (4 * E ^ 2 * X) * h2
  have h5 : (Q - E ^ 2) * (1 - 4 * X * (Q + E ^ 2)) = 0 := by
    linear_combination h3 - h4
  have h6 : (1 - 4 * X * (Q + E ^ 2) : PowerSeries ℤ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  have := (mul_eq_zero.mp h5).resolve_right h6
  exact sub_eq_zero.mp this



noncomputable def G (n : ℕ) : ℕ :=
  Nat.card {p : {p : DyckWord // p.semilength = n} // RootBranchesEven p.1}

lemma good_zero : RootBranchesEven 0 := by
  rw [RootBranchesEven]; simp

lemma good_nest_add (q r : DyckWord) :
    RootBranchesEven (q.nest + r) ↔ Even (q.semilength + 1) ∧ RootBranchesEven r := by
  have h0 : q.nest ≠ 0 := DyckWord.nest_ne_zero
  have h1 : q.nest + r ≠ 0 := by
    intro h
    have := congrArg DyckWord.semilength h
    simp at this
  rw [RootBranchesEven, dif_neg h1, DyckWord.insidePart_add h0, DyckWord.outsidePart_add h0,
    DyckWord.insidePart_nest, DyckWord.outsidePart_nest, zero_add]

lemma eq_zero_of_semilength {p : DyckWord} (h : p.semilength = 0) : p = 0 := by
  by_contra hp
  have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
  omega

lemma good_ne {p : DyckWord} (h : p ≠ 0) :
    RootBranchesEven p ↔ Even (p.insidePart.semilength + 1) ∧ RootBranchesEven p.outsidePart := by
  rw [RootBranchesEven, dif_neg h]

lemma ne_zero_of_semilength {p : DyckWord} {m : ℕ} (h : p.semilength = m + 1) : p ≠ 0 := by
  rintro rfl
  simp at h

lemma G_zero : G 0 = 1 := by
  unfold G
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨⟨0, rfl⟩, good_zero⟩, ?_⟩
  rintro ⟨⟨p, hp⟩, -⟩
  have := eq_zero_of_semilength hp
  subst this
  rfl

lemma fiber_card (m i : ℕ) (hi : i ≤ m) :
    Nat.card {p : {p : DyckWord // p.semilength = m + 1} //
      RootBranchesEven p.1 ∧ p.1.insidePart.semilength = i} =
    if Even (i + 1) then catalan i * G (m - i) else 0 := by
  split_ifs with he
  · have e : {p : {p : DyckWord // p.semilength = m + 1} //
        RootBranchesEven p.1 ∧ p.1.insidePart.semilength = i} ≃
        {q : DyckWord // q.semilength = i} ×
          {r : {r : DyckWord // r.semilength = m - i} // RootBranchesEven r.1} :=
      { toFun := fun p => (⟨p.1.1.insidePart, p.2.2⟩,
          ⟨⟨p.1.1.outsidePart, by
            have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one
              (ne_zero_of_semilength p.1.2)
            have h2 := p.1.2
            have h3 := p.2.2
            omega⟩, ((good_ne (ne_zero_of_semilength p.1.2)).1 p.2.1).2⟩)
        invFun := fun qr => ⟨⟨qr.1.1.nest + qr.2.1.1, by
            have h1 := qr.1.2
            have h2 := qr.2.1.2
            simp only [DyckWord.semilength_add, DyckWord.semilength_nest]
            omega⟩, (good_nest_add _ _).2 ⟨by rw [qr.1.2]; exact he, qr.2.2⟩, by
            simp only
            rw [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest]
            exact qr.1.2⟩
        left_inv := fun p => by
          apply Subtype.ext; apply Subtype.ext
          exact DyckWord.nest_insidePart_add_outsidePart (ne_zero_of_semilength p.1.2)
        right_inv := fun qr => by
          apply Prod.ext
          · apply Subtype.ext
            simp only
            rw [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest]
          · apply Subtype.ext; apply Subtype.ext
            simp only
            rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest,
              zero_add] }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card,
      DyckWord.card_dyckWord_semilength_eq_catalan]
    rfl
  · rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨⟨p, hp⟩, hg, hs⟩
    have := ((good_ne (ne_zero_of_semilength hp)).1 hg).1
    simp only at hs
    rw [hs] at this
    exact he this

lemma G_succ (m : ℕ) : G (m + 1) =
    ∑ i ∈ range (m + 1), if Even (i + 1) then catalan i * G (m - i) else 0 := by
  classical
  have h1 : G (m + 1) = (univ.filter
      (fun p : {p : DyckWord // p.semilength = m + 1} => RootBranchesEven p.1)).card := by
    unfold G
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h1, card_eq_sum_card_fiberwise (f := fun p => p.1.insidePart.semilength)
    (t := range (m + 1))]
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [← fiber_card m i (by omega), Nat.card_eq_fintype_card, Fintype.card_subtype,
      filter_filter]
  · intro p _
    simp only [coe_range, Set.mem_Iio]
    have := DyckWord.semilength_insidePart_lt (ne_zero_of_semilength p.2)
    rw [p.2] at this
    exact this


lemma sum_range_two_mul_nat (f : ℕ → ℕ) (N : ℕ) :
    ∑ k ∈ range (2 * N), f k = ∑ i ∈ range N, (f (2 * i) + f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

lemma G_odd : ∀ n, G (2 * n + 1) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [G_succ]
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    split_ifs with he
    · obtain ⟨k, hk⟩ := he
      have hk2 : 2 * n - i = 2 * (n - k) + 1 := by omega
      rw [hk2, ih (n - k) (by omega), mul_zero]
    · rfl

lemma G_even_succ (n : ℕ) :
    G (2 * (n + 1)) = ∑ k ∈ range (n + 1), catalan (2 * k + 1) * G (2 * (n - k)) := by
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, G_succ,
    show 2 * n + 1 + 1 = 2 * (n + 1) by ring, sum_range_two_mul_nat]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have h1 : ¬ Even (2 * k + 1) := by
    rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k
  have h2 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
  rw [if_neg h1, if_pos h2, zero_add, show 2 * n + 1 - (2 * k + 1) = 2 * (n - k) by omega]

noncomputable def S : PowerSeries ℤ := mk (fun n => (G (2 * n) : ℤ))

lemma hS : S = 1 + X * (P * S) := by
  ext n
  rcases n with _ | m
  · simp [S, G_zero]
  · rw [map_add, coeff_one, if_neg (by omega), coeff_succ_X_mul, coeff_mul_range, zero_add]
    simp only [S, P, coeff_mk]
    rw [G_even_succ]
    push_cast
    rfl

lemma S_eq : S = P + 2 * E - 2 * E ^ 2 := by
  have h1 : E = 1 + 2 * X * E * P := by
    have h := hE; rw [two_eq] at h; conv_lhs => rw [h]
    ring
  have h2 := hP
  have h3 := hS
  have h4 : (S - (P + 2 * E - 2 * E ^ 2)) * (1 - X * P) = 0 := by
    linear_combination h3 - (1 - E) * h1 - h2
  have h6 : (1 - X * P : PowerSeries ℤ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right h6)

lemma G_formula (n : ℕ) :
    (G (2 * n) : ℤ) = (catalan (2 * n + 1) : ℤ) + 2 * (catalan (2 * n) : ℤ) -
      (2 : ℤ) ^ (2 * n + 1) * (catalan n : ℤ) := by
  have h := congrArg (coeff n) S_eq
  rw [← Q_eq, ← two_eq, map_sub, map_add, coeff_C_mul, coeff_C_mul] at h
  simp only [S, P, E, Q, coeff_mk, c] at h
  rw [h, pow_succ, pow_mul]
  norm_num
  ring

lemma trees_eq (n : ℕ) : (trees n : ℤ) = a n := by
  rw [a, ← G_formula]
  unfold trees G
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm]

end OMA.P_oeis_a066357_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a066357_c2.main :=
  ⟨OMA.P_oeis_a066357_c2.Parent.parent_conj, OMA.P_oeis_a066357_c2.trees_eq⟩
