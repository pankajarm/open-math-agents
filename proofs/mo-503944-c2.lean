import OMAStatements.S_mo_503944_c2
import Mathlib

namespace OMA.P_mo_503944_c2

open OMA.S_mo_503944_c2

variable {R : Type} [CommRing R] [Algebra ℂ R]

lemma jsq : (algebraMap ℂ R Complex.I) ^ 2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

lemma jcube : (algebraMap ℂ R Complex.I) ^ 3 = -(algebraMap ℂ R Complex.I) := by
  rw [pow_succ, jsq]; ring

lemma jfour : (algebraMap ℂ R Complex.I) ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, jsq]; ring

lemma row2 (d : Fin 4 → Derivation ℂ R R) (A ψ : Fin 4 → R) :
    diracExpr d A ψ 2 = psi3 d A (ψ 0) (ψ 1) - ψ 2 := by
  simp only [diracExpr, psi3, Fin.sum_univ_four, gamma, eta]
  simp [Algebra.smul_def, map_neg]
  ring_nf
  try simp only [jsq, jcube, jfour]
  try ring_nf

lemma row3 (d : Fin 4 → Derivation ℂ R R) (A ψ : Fin 4 → R) :
    diracExpr d A ψ 3 = psi4 d A (ψ 0) (ψ 1) - ψ 3 := by
  simp only [diracExpr, psi4, Fin.sum_univ_four, gamma, eta]
  simp [Algebra.smul_def, map_neg]
  ring_nf
  try simp only [jsq, jcube, jfour]
  try ring_nf

lemma row0 (d : Fin 4 → Derivation ℂ R R) (hc : ∀ μ ν (f : R), d μ (d ν f) = d ν (d μ f))
    (A ψ : Fin 4 → R) (h2 : ψ 2 = psi3 d A (ψ 0) (ψ 1)) (h3 : ψ 3 = psi4 d A (ψ 0) (ψ 1)) :
    diracExpr d A ψ 0 = -(boxPrime d A (ψ 0) + (Complex.I • rs d A 2) * ψ 0 +
      (Complex.I • rs d A 0 + rs d A 1) * ψ 1) := by
  simp only [diracExpr, Fin.sum_univ_four, gamma, eta]
  simp
  rw [h2, h3]
  simp only [psi3, psi4, boxPrime, rs, elec, mag, fieldTensor, eta, Fin.sum_univ_four,
    Algebra.smul_def]
  simp [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, map_neg, map_ofNat,
    hc 1 0 (ψ 0), hc 2 0 (ψ 0), hc 3 0 (ψ 0), hc 2 1 (ψ 0), hc 3 1 (ψ 0), hc 3 2 (ψ 0),
    hc 1 0 (ψ 1), hc 2 0 (ψ 1), hc 3 0 (ψ 1), hc 2 1 (ψ 1), hc 3 1 (ψ 1), hc 3 2 (ψ 1)]
  ring_nf
  try simp only [jsq, jcube, jfour]
  try ring_nf

lemma row1 (d : Fin 4 → Derivation ℂ R R) (hc : ∀ μ ν (f : R), d μ (d ν f) = d ν (d μ f))
    (A ψ : Fin 4 → R) (h2 : ψ 2 = psi3 d A (ψ 0) (ψ 1)) (h3 : ψ 3 = psi4 d A (ψ 0) (ψ 1)) :
    diracExpr d A ψ 1 = -((Complex.I • rs d A 0 - rs d A 1) * ψ 0 + boxPrime d A (ψ 1) -
      (Complex.I • rs d A 2) * ψ 1) := by
  simp only [diracExpr, Fin.sum_univ_four, gamma, eta]
  simp
  rw [h2, h3]
  simp only [psi3, psi4, boxPrime, rs, elec, mag, fieldTensor, eta, Fin.sum_univ_four,
    Algebra.smul_def]
  simp [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, map_neg, map_ofNat,
    hc 1 0 (ψ 0), hc 2 0 (ψ 0), hc 3 0 (ψ 0), hc 2 1 (ψ 0), hc 3 1 (ψ 0), hc 3 2 (ψ 0),
    hc 1 0 (ψ 1), hc 2 0 (ψ 1), hc 3 0 (ψ 1), hc 2 1 (ψ 1), hc 3 1 (ψ 1), hc 3 2 (ψ 1)]
  ring_nf
  try simp only [jsq, jcube, jfour]
  try ring_nf

lemma boxPrime_neg (d : Fin 4 → Derivation ℂ R R) (A : Fin 4 → R) (g : R) :
    boxPrime d A (-g) = -boxPrime d A g := by
  simp only [boxPrime, map_neg, smul_neg, Finset.sum_neg_distrib, mul_neg]
  ring

end OMA.P_mo_503944_c2

open OMA.S_mo_503944_c2

theorem OMA.solution : type_of% @OMA.S_mo_503944_c2.main := by
  intro R _ _ d hc A ψ
  have hiff : diracExpr d A ψ = 0 ↔
      (ψ 2 = psi3 d A (ψ 0) (ψ 1) ∧ ψ 3 = psi4 d A (ψ 0) (ψ 1) ∧
          boxPrime d A (ψ 0) + (Complex.I • rs d A 2) * ψ 0 +
            (Complex.I • rs d A 0 + rs d A 1) * ψ 1 = 0 ∧
          (Complex.I • rs d A 0 - rs d A 1) * ψ 0 + boxPrime d A (ψ 1) -
            (Complex.I • rs d A 2) * ψ 1 = 0) := by
    constructor
    · intro h
      have e2 : diracExpr d A ψ 2 = 0 := by rw [h]; rfl
      have e3 : diracExpr d A ψ 3 = 0 := by rw [h]; rfl
      rw [OMA.P_mo_503944_c2.row2] at e2
      rw [OMA.P_mo_503944_c2.row3] at e3
      have h2 := (sub_eq_zero.mp e2).symm
      have h3 := (sub_eq_zero.mp e3).symm
      refine ⟨h2, h3, ?_, ?_⟩
      · have e0 := OMA.P_mo_503944_c2.row0 d hc A ψ h2 h3
        rw [h, Pi.zero_apply] at e0
        exact neg_eq_zero.mp e0.symm
      · have e1 := OMA.P_mo_503944_c2.row1 d hc A ψ h2 h3
        rw [h, Pi.zero_apply] at e1
        exact neg_eq_zero.mp e1.symm
    · rintro ⟨h2, h3, e0, e1⟩
      funext a
      fin_cases a
      · change diracExpr d A ψ 0 = 0
        rw [OMA.P_mo_503944_c2.row0 d hc A ψ h2 h3, e0, neg_zero]
      · change diracExpr d A ψ 1 = 0
        rw [OMA.P_mo_503944_c2.row1 d hc A ψ h2 h3, e1, neg_zero]
      · change diracExpr d A ψ 2 = 0
        rw [OMA.P_mo_503944_c2.row2, ← h2, sub_self]
      · change diracExpr d A ψ 3 = 0
        rw [OMA.P_mo_503944_c2.row3, ← h3, sub_self]
  refine ⟨hiff, ?_⟩
  intro u hu
  rw [hiff]
  set X := boxPrime d A (ψ 0) + (Complex.I • rs d A 2) * ψ 0 with hX
  have k1 : X + (Complex.I • rs d A 0 + rs d A 1) * ψ 1 = 0 ↔ ψ 1 = -((u⁻¹ : Rˣ) * X) := by
    rw [← hu]
    constructor
    · intro h
      have hm : (u : R) * ψ 1 = -X := by linear_combination h
      calc ψ 1 = ((u⁻¹ : Rˣ) : R) * ((u : R) * ψ 1) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = -((u⁻¹ : Rˣ) * X) := by rw [hm, mul_neg]
    · intro h
      rw [h, mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
      ring
  constructor
  · rintro ⟨h2, h3, e0, e1⟩
    have hp1 := k1.mp e0
    refine ⟨hp1, h2, h3, ?_⟩
    rw [hp1, OMA.P_mo_503944_c2.boxPrime_neg] at e1
    linear_combination -e1
  · rintro ⟨hp1, h2, h3, e⟩
    refine ⟨h2, h3, k1.mpr hp1, ?_⟩
    rw [hp1, OMA.P_mo_503944_c2.boxPrime_neg]
    linear_combination -e
