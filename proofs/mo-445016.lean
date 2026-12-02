import OMAStatements.S_mo_445016
import Mathlib

namespace OMA.S_mo_445016

open Finset MvPolynomial
open scoped BigOperators

private lemma euler_X_sq_mul_X_sq (i a b : Fin 5) (hab : a ≠ b) :
    euler i (X a ^ 2 * X b ^ 2) =
      if i = a ∨ i = b then C (2 : ℚ) * X a ^ 2 * X b ^ 2 else 0 := by
  unfold euler
  rw [Derivation.leibniz, pderiv_pow, pderiv_pow, pderiv_X, pderiv_X]
  by_cases hia : i = a
  · subst hia
    have hib : i ≠ b := hab
    simp only [↓reduceIte, true_or, Pi.single_eq_same, Pi.single_eq_of_ne hib.symm, map_ofNat]
    ring
  · by_cases hib : i = b
    · subst hib
      simp only [↓reduceIte, or_true, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hia), map_ofNat]
      ring
    · simp only [hia, hib, or_self, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hia),
        Pi.single_eq_of_ne (Ne.symm hib)]
      ring

private lemma euler_m22 (i : Fin 5) :
    euler i m22 = ∑ k ∈ univ.filter (fun k => k ≠ i), C (2 : ℚ) * X i ^ 2 * X k ^ 2 := by
  unfold m22
  simp only [euler, map_sum, Finset.mul_sum]
  have hterm : ∀ a : Fin 5, ∀ b ∈ univ.filter (fun j => a < j),
      X i * pderiv i (X a ^ 2 * X b ^ 2) =
        if i = a ∨ i = b then C (2 : ℚ) * X a ^ 2 * X b ^ 2 else 0 := by
    intro a b hb
    have hab : a ≠ b := ne_of_lt (Finset.mem_filter.1 hb).2
    exact euler_X_sq_mul_X_sq i a b hab
  have h1 : (∑ a : Fin 5, ∑ b ∈ univ.filter (fun j => a < j),
      X i * pderiv i (X a ^ 2 * X b ^ 2)) =
      ∑ a : Fin 5, ∑ b ∈ univ.filter (fun j => a < j),
        if i = a ∨ i = b then C (2 : ℚ) * X a ^ 2 * X b ^ 2 else 0 :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => hterm a b hb
  rw [h1]
  fin_cases i <;>
    simp [Finset.sum_fin_eq_sum_range, Finset.sum_filter, Finset.sum_range_succ] <;> ring

private lemma euler_sub_euler (i j : Fin 5) (hij : i < j) :
    euler i m22 - euler j m22 =
      C (2 : ℚ) * (X i - X j) * (X i + X j) *
        ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), X k ^ 2 := by
  rw [euler_m22, euler_m22]
  have hsplit : ∀ a b : Fin 5, a ≠ b →
      univ.filter (fun k => k ≠ a) =
        insert b (univ.filter (fun k => k ≠ a ∧ k ≠ b)) := by
    intro a b hab
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hka
      by_cases hkb : k = b
      · exact Or.inl hkb
      · exact Or.inr ⟨hka, hkb⟩
    · rintro (rfl | ⟨hka, _⟩)
      · exact hab.symm
      · exact hka
  have hne : i ≠ j := ne_of_lt hij
  rw [hsplit i j hne, hsplit j i hne.symm]
  have hnoti : j ∉ univ.filter (fun k => k ≠ i ∧ k ≠ j) := by simp
  have hnotj : i ∉ univ.filter (fun k => k ≠ j ∧ k ≠ i) := by simp
  rw [Finset.sum_insert hnoti, Finset.sum_insert hnotj]
  have hfilt : univ.filter (fun k => k ≠ j ∧ k ≠ i) = univ.filter (fun k => k ≠ i ∧ k ≠ j) := by
    ext k; simp [and_comm]
  rw [hfilt, Finset.mul_sum]
  have hcancel : (C (2 : ℚ) * X i ^ 2 * X j ^ 2 +
      ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), C (2 : ℚ) * X i ^ 2 * X k ^ 2) -
      (C (2 : ℚ) * X j ^ 2 * X i ^ 2 +
      ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), C (2 : ℚ) * X j ^ 2 * X k ^ 2) =
      ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j),
        (C (2 : ℚ) * X i ^ 2 * X k ^ 2 - C (2 : ℚ) * X j ^ 2 * X k ^ 2) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hcancel]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma X_sub_X_ne_zero (i j : Fin 5) (hij : i < j) : (X i - X j : R) ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (fun k : Fin 5 => if k = i then (1 : ℚ) else 0)) h
  simp [ne_of_gt hij] at hev

private lemma coeff_sq_mul_sq_exponent211 (a b : Fin 5) :
    (X a ^ 2 * X b ^ 2 : R).coeff exponent211 = 0 := by
  have hmon : (X a ^ 2 * X b ^ 2 : R) = monomial (Finsupp.single a 2 + Finsupp.single b 2) 1 := by
    simp [X, monomial_pow, monomial_mul]
  rw [hmon, coeff_monomial]
  split_ifs with h
  · exfalso
    have h1 := congrArg (fun f : Fin 5 →₀ ℕ => f 1) h
    simp only [Finsupp.add_apply, Finsupp.single_apply, exponent211] at h1
    fin_cases a <;> fin_cases b <;> simp at h1
  · rfl

private lemma euler_euler_m22_coeff (i : Fin 5) :
    (euler i (euler i m22)).coeff exponent211 = 0 := by
  rw [euler_m22]
  simp only [euler, map_sum, Finset.mul_sum, coeff_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hki : i ≠ k := (Finset.mem_filter.1 hk).2.symm
  have hderiv : X i * pderiv i (C (2 : ℚ) * X i ^ 2 * X k ^ 2) =
      C (4 : ℚ) * (X i ^ 2 * X k ^ 2) := by
    have hmul : C (2 : ℚ) * X i ^ 2 * X k ^ 2 = C (2 : ℚ) * (X i ^ 2 * X k ^ 2) := by ring
    rw [hmul, pderiv_C_mul, Derivation.leibniz, pderiv_pow, pderiv_pow, pderiv_X, pderiv_X]
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hki.symm, map_ofNat]
    ring
  rw [hderiv, coeff_C_mul, coeff_sq_mul_sq_exponent211, mul_zero]

private lemma coeff_X_mul_X_mul_X_sq_exponent211 (i j k : Fin 5) (hij : i < j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (X i * X j * X k ^ 2 : R).coeff exponent211 =
      if i = 1 ∧ j = 2 ∧ k = 0 then 1 else 0 := by
  have hmon : (X i * X j * X k ^ 2 : R) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 2) 1 := by
    simp [X, monomial_pow, monomial_mul]
  rw [hmon, coeff_monomial]
  have hiff : Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 2 = exponent211 ↔
      i = 1 ∧ j = 2 ∧ k = 0 := by
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 5 →₀ ℕ => f 0) h
      have h1 := congrArg (fun f : Fin 5 →₀ ℕ => f 1) h
      have h2 := congrArg (fun f : Fin 5 →₀ ℕ => f 2) h
      simp only [Finsupp.add_apply, Finsupp.single_apply, exponent211] at h0 h1 h2
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    · rintro ⟨rfl, rfl, rfl⟩
      unfold exponent211
      abel
  by_cases hcond : i = 1 ∧ j = 2 ∧ k = 0
  · rw [if_pos (hiff.2 hcond), if_pos hcond]
  · rw [if_neg (fun h => hcond (hiff.1 h)), if_neg hcond]

private theorem main_proof :
    ∀ α : ℚ, ∃ p : R, hamiltonian α m22 = algebraMap R K p ∧
      p.coeff exponent211 = 2 := by
  intro α
  let q : R := ∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j),
    (X i + X j) ^ 2 * ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), X k ^ 2
  let p : R := C (α / 2) * (∑ i : Fin 5, euler i (euler i m22)) + q
  refine ⟨p, ?_, ?_⟩
  · unfold hamiltonian
    have hsum_eq :
        (∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j),
          algebraMap R K ((X i + X j) * (euler i m22 - euler j m22)) /
            algebraMap R K (X i - X j)) =
        algebraMap R K (C (2 : ℚ) * q) := by
      dsimp only [q]
      rw [map_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.1 hj).2
      have hden : algebraMap R K (X i - X j) ≠ 0 := by
        intro h0
        exact X_sub_X_ne_zero i j hij (IsFractionRing.injective R K (by simpa using h0))
      rw [div_eq_iff hden, ← map_mul, ← map_mul]
      congr 1
      rw [euler_sub_euler i j hij]
      ring
    rw [hsum_eq, ← map_mul, ← map_add]
    congr 1
    dsimp only [p]
    have hhalf : C (1 / 2 : ℚ) * (C (2 : ℚ) * q) = q := by
      rw [← mul_assoc, ← map_mul]
      norm_num
    rw [hhalf]
  · dsimp only [p, q]
    rw [coeff_add, coeff_C_mul, coeff_sum]
    have hfirst : ∑ i : Fin 5, (euler i (euler i m22)).coeff exponent211 = 0 :=
      Finset.sum_eq_zero fun i _ => euler_euler_m22_coeff i
    rw [hfirst, mul_zero, zero_add]
    simp only [coeff_sum]
    have hterm : ∀ i : Fin 5, ∀ j ∈ univ.filter (fun j => i < j),
        (((X i + X j : R) ^ 2 * ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), X k ^ 2)).coeff exponent211 =
          if i = 1 ∧ j = 2 then 2 else 0 := by
      intro i j hj
      have hij : i < j := (Finset.mem_filter.1 hj).2
      rw [Finset.mul_sum, coeff_sum]
      have hinner : ∀ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j),
          (((X i + X j : R) ^ 2 * X k ^ 2)).coeff exponent211 =
            if i = 1 ∧ j = 2 ∧ k = 0 then 2 else 0 := by
        intro k hk
        have hki : k ≠ i := (Finset.mem_filter.1 hk).2.1
        have hkj : k ≠ j := (Finset.mem_filter.1 hk).2.2
        have hexp : ((X i + X j : R) ^ 2 * X k ^ 2) =
            (X i ^ 2 * X k ^ 2) + C (2 : ℚ) * (X i * X j * X k ^ 2) + (X j ^ 2 * X k ^ 2) := by
          simp only [map_ofNat]; ring
        rw [hexp, coeff_add, coeff_add, coeff_C_mul,
          coeff_sq_mul_sq_exponent211 i k, coeff_sq_mul_sq_exponent211 j k,
          coeff_X_mul_X_mul_X_sq_exponent211 i j k hij hki hkj]
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hinner]
      by_cases hij12 : i = 1 ∧ j = 2
      · rcases hij12 with ⟨rfl, rfl⟩
        simp only [true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (0 : Fin 5)]
        · simp
        · intro k _ hk0; simp [hk0]
        · intro h0; simp at h0
      · simp only [hij12, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have : ¬ (i = 1 ∧ j = 2 ∧ k = 0) := fun h => hij12 ⟨h.1, h.2.1⟩
        simp [this]
    have houter : (∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j),
        ((X i + X j) ^ 2 * ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), X k ^ 2).coeff exponent211) =
        ∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j), if i = 1 ∧ j = 2 then (2 : ℚ) else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hterm i j hj
    rw [houter]
    rw [Finset.sum_eq_single (1 : Fin 5)]
    · rw [Finset.sum_eq_single (2 : Fin 5)]
      · simp
      · intro j _ hj2; simp [hj2]
      · intro h2; simp at h2
    · intro i _ hi1
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi1]
    · intro h1; exact (h1 (Finset.mem_univ 1)).elim

end OMA.S_mo_445016

theorem OMA.solution : type_of% @OMA.S_mo_445016.main := OMA.S_mo_445016.main_proof
