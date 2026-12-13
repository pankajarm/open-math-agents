import OMAStatements.S_mo_239538
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open MvPolynomial

noncomputable def hom239W : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin 2) ℂ) :=
  MvPolynomial.aeval (fun i : Fin 2 => Polynomial.C (X i) * Polynomial.X)

lemma dil_mul239W (a b : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    OMA.S_mo_239538.dil a (OMA.S_mo_239538.dil b P) = OMA.S_mo_239538.dil (a * b) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [OMA.S_mo_239538.dil]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : OMA.S_mo_239538.dil a (OMA.S_mo_239538.dil b (X i)) =
        OMA.S_mo_239538.dil (a * b) (X i) := by
      simp only [OMA.S_mo_239538.dil, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      ring
    simp only [map_mul, hp, hX]

lemma dil_one239W (P : MvPolynomial (Fin 2) ℂ) : OMA.S_mo_239538.dil 1 P = P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [OMA.S_mo_239538.dil]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    simp [OMA.S_mo_239538.dil]

lemma iter239W (q : ℂ) (hq : q ≠ 0) (P Q : MvPolynomial (Fin 2) ℂ) (hQ : Q ≠ 0)
    (h : OMA.S_mo_239538.dil q P * Q = P * OMA.S_mo_239538.dil q Q) (n : ℕ) :
    OMA.S_mo_239538.dil (q ^ n) P * Q = P * OMA.S_mo_239538.dil (q ^ n) Q := by
  have hdQ : OMA.S_mo_239538.dil q Q ≠ 0 := by
    intro h0
    apply hQ
    have := congrArg (OMA.S_mo_239538.dil q⁻¹) h0
    rw [dil_mul239W, inv_mul_cancel₀ hq, dil_one239W, map_zero] at this
    exact this
  induction n with
  | zero => simp [dil_one239W]
  | succ n ih =>
    have h1 := congrArg (OMA.S_mo_239538.dil q) ih
    rw [map_mul, map_mul, dil_mul239W, dil_mul239W, ← pow_succ'] at h1
    apply mul_left_cancel₀ hdQ
    linear_combination Q * h1 + OMA.S_mo_239538.dil (q ^ (n+1)) Q * h

lemma eval_hom239W (t : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    Polynomial.eval (C t) (hom239W P) = OMA.S_mo_239538.dil t P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [hom239W, OMA.S_mo_239538.dil]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    have hX : Polynomial.eval (C t) (hom239W (X i)) = OMA.S_mo_239538.dil t (X i) := by
      simp only [hom239W, OMA.S_mo_239538.dil, MvPolynomial.aeval_X, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    simp only [map_mul, Polynomial.eval_mul, hp, hX]

lemma coeff_hom239W (P : MvPolynomial (Fin 2) ℂ) (d : ℕ) :
    (hom239W P).coeff d = homogeneousComponent d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    have h1 : hom239W (monomial s c) =
        Polynomial.C (monomial s c) * Polynomial.X ^ (s 0 + s 1) := by
      rw [hom239W, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
        Fin.prod_univ_two, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp),
        Fin.prod_univ_two]
      simp only [map_mul, map_pow, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
        mul_pow, pow_add]
      ring
    have h2 : (monomial s c : MvPolynomial (Fin 2) ℂ) ∈
        homogeneousSubmodule (Fin 2) ℂ (s 0 + s 1) := by
      apply isHomogeneous_monomial
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    rw [h1, Polynomial.coeff_C_mul_X_pow, homogeneousComponent_of_mem h2]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add]

theorem OMA.solution : type_of% @OMA.S_mo_239538.main := by
  intro q hq hroot P Q hQ hPQ
  obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d Q ≠ 0 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    apply hQ
    rw [← sum_homogeneousComponent Q]
    exact Finset.sum_eq_zero (fun i _ => hcon i)
  refine ⟨d, homogeneousComponent d P, homogeneousComponent d Q,
    homogeneousComponent_isHomogeneous _ _, homogeneousComponent_isHomogeneous _ _, hd, ?_⟩
  have hroots : ∀ n : ℕ, (hom239W P * Polynomial.C Q - Polynomial.C P * hom239W Q).IsRoot
      (C (q ^ n)) := by
    intro n
    show Polynomial.eval _ _ = 0
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_hom239W]
    rw [iter239W q hq P Q hQ hPQ n, sub_self]
  have hinj : Function.Injective (fun n : ℕ => (C (q ^ n) : MvPolynomial (Fin 2) ℂ)) := by
    intro m n hmn
    have h1 : q ^ m = q ^ n := MvPolynomial.C_injective _ _ hmn
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h2 : q ^ n = q ^ m * q ^ (n - m) := by rw [← pow_add]; congr 1; omega
      rw [h2] at h1
      have h3 : q ^ (n - m) = 1 :=
        mul_left_cancel₀ (pow_ne_zero m hq) (by rw [mul_one]; exact h1.symm)
      exact hroot (n - m) (by omega) h3
    · have h2 : q ^ m = q ^ n * q ^ (m - n) := by rw [← pow_add]; congr 1; omega
      rw [h2] at h1
      have h3 : q ^ (m - n) = 1 :=
        mul_left_cancel₀ (pow_ne_zero n hq) (by rw [mul_one]; exact h1)
      exact hroot (m - n) (by omega) h3
  have hF0 : hom239W P * Polynomial.C Q - Polynomial.C P * hom239W Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective hinj)
    rintro x ⟨n, rfl⟩
    exact hroots n
  have hc := congrArg (fun G => Polynomial.coeff G d) hF0
  simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, coeff_hom239W,
    Polynomial.coeff_zero] at hc
  linear_combination -hc
