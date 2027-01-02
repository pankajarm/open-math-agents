import OMAStatements.S_arxiv_2101_09860_c2
import Mathlib

namespace QOns
open OMA.S_arxiv_2101_09860_c2

variable {F A : Type} [Field F] [Ring A] [Algebra F A]

/-- The two q-Dolan/Grady relations as elements (left side minus right side). -/
def D1 (q : F) (x y : A) : A :=
  brk x (qcomm q⁻¹ x (qcomm q x y)) - (q ^ 2 - q⁻¹ ^ 2) ^ 2 • brk y x
def D2 (q : F) (x y : A) : A :=
  brk y (qcomm q⁻¹ y (qcomm q y x)) - (q ^ 2 - q⁻¹ ^ 2) ^ 2 • brk x y

def eWm (q : F) (x y : A) : A := ((1) / (1) : F) • (y) + ((q^4) / ((q^2-1)^2 * (q^2+1)^2) : F) • (y * x * x) + ((-q^6 - q^2) / ((q^2-1)^2 * (q^2+1)^2) : F) • (x * y * x) + ((q^4) / ((q^2-1)^2 * (q^2+1)^2) : F) • (x * x * y)

def eWp (q : F) (x y : A) : A := ((1) / (1) : F) • (x) + ((q^4) / ((q^2-1)^2 * (q^2+1)^2) : F) • (y * y * x) + ((-q^6 - q^2) / ((q^2-1)^2 * (q^2+1)^2) : F) • (y * x * y) + ((q^4) / ((q^2-1)^2 * (q^2+1)^2) : F) • (x * y * y)

def eG1 (q : F) (x y : A) : A := ((q) / (1) : F) • (y * x) + ((-1) / (q^1) : F) • (x * y)

def eT1 (q : F) (x y : A) : A := ((-1) / (q^1) : F) • (y * x) + ((q) / (1) : F) • (x * y)

def eB2 (q : F) (x y : A) : A := ((1 - q^2) / (q^2) : F) • (x * x) + ((-1) / ((q^2-1)^2) : F) • (y * x * y * x) + ((1) / ((q^2-1)^2 * (q^2+1)^1) : F) • (y * y * x * x) + ((q^2) / ((q^2-1)^2) : F) • (x * y * x * y) + ((-q^4) / ((q^2-1)^2 * (q^2+1)^1) : F) • (x * x * y * y) + ((1 - q^2) / (q^2) : F) • (y * y)

def eT2 (q : F) (x y : A) : A := ((q^3 - q) / ((q^4+1)^1) : F) • (x * x) + ((2*q^5 + q^3 + q) / ((q^2-1)^2 * (q^2+1)^2 * (q^4+1)^1) : F) • (y * x * y * x) + ((-q^3) / ((q^2-1)^2 * (q^2+1)^1 * (q^4+1)^1) : F) • (y * y * x * x) + ((-q^11 - q^9 - 2*q^7) / ((q^2-1)^2 * (q^2+1)^2 * (q^4+1)^1) : F) • (x * y * x * y) + ((q^7) / ((q^2-1)^2 * (q^2+1)^1 * (q^4+1)^1) : F) • (x * x * y * y) + ((q^3 - q) / ((q^4+1)^1) : F) • (y * y) + ((q^7 + q^5 + q^3) / ((q^2-1)^1 * (q^2+1)^2 * (q^4+1)^1) : F) • (y * x * x * y) + ((q^7 + q^5 + q^3) / ((q^2-1)^1 * (q^2+1)^2 * (q^4+1)^1) : F) • (x * y * y * x)

def eG2 (q : F) (x y : A) : A := ((q^3 - q) / ((q^4+1)^1) : F) • (x * x) + ((-q^11 - q^9 - 2*q^7) / ((q^2-1)^2 * (q^2+1)^2 * (q^4+1)^1) : F) • (y * x * y * x) + ((q^7) / ((q^2-1)^2 * (q^2+1)^1 * (q^4+1)^1) : F) • (y * y * x * x) + ((2*q^5 + q^3 + q) / ((q^2-1)^2 * (q^2+1)^2 * (q^4+1)^1) : F) • (x * y * x * y) + ((-q^3) / ((q^2-1)^2 * (q^2+1)^1 * (q^4+1)^1) : F) • (x * x * y * y) + ((q^3 - q) / ((q^4+1)^1) : F) • (y * y) + ((q^7 + q^5 + q^3) / ((q^2-1)^1 * (q^2+1)^2 * (q^4+1)^1) : F) • (y * x * x * y) + ((q^7 + q^5 + q^3) / ((q^2-1)^1 * (q^2+1)^2 * (q^4+1)^1) : F) • (x * y * y * x)

lemma r_a (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    brk x (eWm q x y) =
    ((q^4) / ((q^2-1)^2 * (q^2+1)^2) : F) • ((D1 q x y)) := by
  simp only [eWm, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

lemma r_b (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    brk y (eWp q x y) =
    ((q^4) / ((q^2-1)^2 * (q^2+1)^2) : F) • ((D2 q x y)) := by
  simp only [eWp, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

lemma r_c (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    brk x (eWp q x y) - brk (eWm q x y) y =
    0 := by
  simp only [eWm, eWp, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

lemma r_d (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    qcomm q x (eG2 q x y) - qcomm q (eT2 q x y) x =
    ((q^4) / ((q^2-1)^1 * (q^2+1)^1 * (q^4+1)^1) : F) • ((D1 q x y) * (y)) + ((q^4) / ((q^2-1)^1 * (q^2+1)^1 * (q^4+1)^1) : F) • ((y) * (D1 q x y)) := by
  simp only [eT2, eG2, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

lemma r_e (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    qcomm q (eG2 q x y) y - qcomm q y (eT2 q x y) =
    ((-q^4) / ((q^2-1)^1 * (q^2+1)^1 * (q^4+1)^1) : F) • ((D2 q x y) * (x)) + ((-q^4) / ((q^2-1)^1 * (q^2+1)^1 * (q^4+1)^1) : F) • ((x) * (D2 q x y)) := by
  simp only [eT2, eG2, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

lemma r_f (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    brk x (eG2 q x y) + brk (eG1 q x y) (eWm q x y) =
    ((-q^3) / ((q^2-1)^2 * (q^2+1)^1 * (q^4+1)^1) : F) • ((D1 q x y) * (y)) + ((q^7) / ((q^2-1)^2 * (q^2+1)^1 * (q^4+1)^1) : F) • ((y) * (D1 q x y)) := by
  simp only [eWm, eG1, eG2, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

lemma r_g (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    brk x (eT2 q x y) + brk (eT1 q x y) (eWm q x y) =
    ((q^7) / ((q^2-1)^2 * (q^2+1)^1 * (q^4+1)^1) : F) • ((D1 q x y) * (y)) + ((-q^3) / ((q^2-1)^2 * (q^2+1)^1 * (q^4+1)^1) : F) • ((y) * (D1 q x y)) := by
  simp only [eWm, eT1, eT2, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

lemma r_h (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    brk y (eG2 q x y) + brk (eG1 q x y) (eWp q x y) =
    ((q^7) / ((q^2-1)^2 * (q^2+1)^1 * (q^4+1)^1) : F) • ((D2 q x y) * (x)) + ((-q^3) / ((q^2-1)^2 * (q^2+1)^1 * (q^4+1)^1) : F) • ((x) * (D2 q x y)) := by
  simp only [eWp, eG1, eG2, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

lemma r_i (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    brk y (eT2 q x y) + brk (eT1 q x y) (eWp q x y) =
    ((-q^3) / ((q^2-1)^2 * (q^2+1)^1 * (q^4+1)^1) : F) • ((D2 q x y) * (x)) + ((q^7) / ((q^2-1)^2 * (q^2+1)^1 * (q^4+1)^1) : F) • ((x) * (D2 q x y)) := by
  simp only [eWp, eT1, eT2, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

lemma r_j (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    brk (eG1 q x y) (eG2 q x y) =
    ((q^2) / ((q^4+q^2+1)^1) : F) • ((D1 q x y)) + ((q^2) / ((q^4+q^2+1)^1) : F) • ((D2 q x y)) + ((q^10) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^2+1)^1 * (q^4+1)^1) : F) • ((D2 q x y) * (x * x)) + ((q^4) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^2+1)^1 * (q^4+1)^1) : F) • ((D1 q x y) * (y * y)) + ((-q^6) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^4+1)^1) : F) • ((x) * (D2 q x y) * (x)) + ((-q^6) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^4+1)^1) : F) • ((y) * (D1 q x y) * (y)) + ((q^4) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^2+1)^1 * (q^4+1)^1) : F) • ((x * x) * (D2 q x y)) + ((q^10) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^2+1)^1 * (q^4+1)^1) : F) • ((y * y) * (D1 q x y)) := by
  have h4' : q^2*(q^2+1)+1 ≠ 0 := by intro h; exact h4 (by linear_combination h)
  simp only [eG1, eG2, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

lemma r_k (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    brk (eT1 q x y) (eT2 q x y) =
    ((q^2) / ((q^4+q^2+1)^1) : F) • ((D1 q x y)) + ((q^2) / ((q^4+q^2+1)^1) : F) • ((D2 q x y)) + ((q^4) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^2+1)^1 * (q^4+1)^1) : F) • ((D2 q x y) * (x * x)) + ((q^10) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^2+1)^1 * (q^4+1)^1) : F) • ((D1 q x y) * (y * y)) + ((-q^6) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^4+1)^1) : F) • ((x) * (D2 q x y) * (x)) + ((-q^6) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^4+1)^1) : F) • ((y) * (D1 q x y) * (y)) + ((q^10) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^2+1)^1 * (q^4+1)^1) : F) • ((x * x) * (D2 q x y)) + ((q^4) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^2+1)^1 * (q^4+1)^1) : F) • ((y * y) * (D1 q x y)) := by
  have h4' : q^2*(q^2+1)+1 ≠ 0 := by intro h; exact h4 (by linear_combination h)
  simp only [eT1, eT2, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

lemma r_l (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    brk (eT1 q x y) (eG2 q x y) + brk (eG1 q x y) (eT2 q x y) =
    ((-q^4 - 1) / ((q^4+q^2+1)^1) : F) • ((D1 q x y)) + ((-q^4 - 1) / ((q^4+q^2+1)^1) : F) • ((D2 q x y)) + ((-q^6) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^4+1)^1) : F) • ((D2 q x y) * (x * x)) + ((-q^6) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^4+1)^1) : F) • ((D1 q x y) * (y * y)) + ((q^10 + q^2) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^4+1)^1) : F) • ((x) * (D2 q x y) * (x)) + ((q^10 + q^2) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^4+1)^1) : F) • ((y) * (D1 q x y) * (y)) + ((-q^6) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^4+1)^1) : F) • ((x * x) * (D2 q x y)) + ((-q^6) / ((q^2-1)^2 * (q^4+q^2+1)^1 * (q^4+1)^1) : F) • ((y * y) * (D1 q x y)) := by
  have h4' : q^2*(q^2+1)+1 ≠ 0 := by intro h; exact h4 (by linear_combination h)
  simp only [eG1, eT1, eT2, eG2, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

lemma r_d0 (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    qcomm q x (eG1 q x y) - qcomm q (eT1 q x y) x =
    0 := by
  simp only [eG1, eT1, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

lemma r_e0 (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0) (h4 : q^4+q^2+1 ≠ 0) :
    qcomm q (eG1 q x y) y - qcomm q y (eT1 q x y) =
    0 := by
  simp only [eG1, eT1, brk, qcomm, D1, D2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

section link
variable (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (h3 : q^4+1 ≠ 0)

include h0 in
lemma s1 : q - q⁻¹ = (q^2-1)/q := by field_simp
include h0 in
lemma s2 : q^2 - q⁻¹^2 = (q^2-1)*(q^2+1)/q^2 := by field_simp; ring
include h0 in
lemma s3 : q⁻¹^2 - 1 = -(q^2-1)/q^2 := by field_simp; ring
include h0 h1 in
lemma n1 : qnum q 1 = 1 := by
  rw [qnum, pow_one, pow_one, s1 q h0]; field_simp
include h0 h1 in
lemma n2 : qnum q 2 = (q^2+1)/q := by
  rw [qnum, s2 q h0, s1 q h0]; field_simp
include h0 h1 in
lemma n3 : qnum q 3 = (q^4+q^2+1)/q^2 := by
  rw [qnum, s1 q h0]; field_simp; ring
include h0 h1 in
lemma n4 : qnum q 4 = (q^2+1)*(q^4+1)/q^3 := by
  rw [qnum, s1 q h0]; field_simp; ring

include h0 h1 h2 h3 in
lemma lT1 : Gt q x y 1 = eT1 q x y := by
  rw [Gt]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, mul_one, pow_one, Bd, Bdelta]
  rw [s1 q h0, s3 q h0, n1 q h0 h1, n2 q h0 h1, eT1]
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

include h0 h1 h2 in
lemma lB2 : Bd q x y 2 = eB2 q x y := by
  rw [Bd]
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.sub_zero, Bone, Bdelta, brk]
  rw [s1 q h0, s2 q h0, s3 q h0, eB2]
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

include h0 h1 h2 h3 in
lemma lT2 : Gt q x y 2 = eT2 q x y := by
  rw [Gt]
  simp only [Fin.sum_univ_one, Fin.val_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero,
    Nat.sub_zero, mul_one, pow_one, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one,
    show (1 + 1 : ℕ) = 2 from rfl, show (2 * 2 : ℕ) = 4 from rfl, show (4 - 1 : ℕ) = 3 from rfl,
    show ((0:ℕ) ≤ 1) = True by simp, show ((2:ℕ) ≤ 1) = False by simp, if_true, if_false, add_zero]
  rw [lT1 q x y h0 h1 h2 h3, lB2 q x y h0 h1 h2, s1 q h0, s3 q h0, n2 q h0 h1, n3 q h0 h1, n4 q h0 h1]
  simp only [Bd, Bdelta, eT1, eT2, eB2, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
    smul_add, smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

include h0 h1 h2 h3 in
lemma lM1 : Wm q x y 1 = eWm q x y := by
  simp only [Wm, W, zero_add]
  rw [lT1 q x y h0 h1 h2 h3, s2 q h0]
  simp only [qcomm, eT1, eWm, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
    smul_add, smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

include h0 h1 h2 h3 in
lemma lP1 : Wp q x y 1 = eWp q x y := by
  simp only [Wp, W, zero_add]
  rw [lT1 q x y h0 h1 h2 h3, s2 q h0]
  simp only [qcomm, eT1, eWp, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
    smul_add, smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

include h0 h1 h2 h3 in
lemma lG0 : G q x y 0 = eG1 q x y := by
  rw [G, zero_add, lT1 q x y h0 h1 h2 h3]
  simp only [Wm, W, brk, eT1, eG1, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
    smul_add, smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)

include h0 h1 h2 h3 in
lemma lG1 : G q x y 1 = eG2 q x y := by
  rw [G, show (1 + 1 : ℕ) = 2 from rfl, lT2 q x y h0 h1 h2 h3, lM1 q x y h0 h1 h2 h3]
  simp only [brk, eT2, eG2, eWm, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
    smul_add, smul_smul, mul_assoc, mul_one, one_mul]
  match_scalars <;> (try field_simp) <;> (try ring)
end link

lemma cself (X : A) : brk X X = 0 := sub_self _
lemma cneg (X Y : A) : brk X Y = - brk Y X := by simp [brk]
lemma cswap {X Y Z T : A} (h : brk X Y + brk Z T = 0) : brk T Z + brk Y X = 0 := by
  rw [cneg T Z, cneg Y X, ← neg_eq_zero, ← h]; abel
lemma czero {X Y : A} (h : brk X Y = 0) : brk Y X = 0 := by rw [cneg, h, neg_zero]

/-- Relations that hold by construction. -/
lemma auto (q : F) (x y : A) (h0 : q ≠ 0) (h1 : q^2-1 ≠ 0) (h2 : q^2+1 ≠ 0) (k : ℕ) :
    brk (Wm q x y k) y = (q + q⁻¹)⁻¹ • (Gt q x y (k + 1) - G q x y k) ∧
    qcomm q (Gt q x y (k + 1)) x = (-(q ^ 2 - q⁻¹ ^ 2) ^ 2) • Wm q x y (k + 1) - (-(q ^ 2 - q⁻¹ ^ 2) ^ 2) • Wp q x y k ∧
    qcomm q y (Gt q x y (k + 1)) = (-(q ^ 2 - q⁻¹ ^ 2) ^ 2) • Wp q x y (k + 1) - (-(q ^ 2 - q⁻¹ ^ 2) ^ 2) • Wm q x y k := by
  have hb : q + q⁻¹ ≠ 0 := by
    have : q + q⁻¹ = (q^2+1)/q := by field_simp
    rw [this]; exact div_ne_zero h2 h0
  have ht : (q ^ 2 - q⁻¹ ^ 2) ^ 2 ≠ 0 := by
    rw [s2 q h0]; exact pow_ne_zero _ (div_ne_zero (mul_ne_zero h1 h2) (pow_ne_zero _ h0))
  refine ⟨?_, ?_, ?_⟩
  · rw [G, sub_add_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hb, one_smul, cneg]
  · have : Wm q x y (k + 1) = Wp q x y k - ((q ^ 2 - q⁻¹ ^ 2) ^ 2)⁻¹ • qcomm q (Gt q x y (k + 1)) x := rfl
    rw [this, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ ht]; simp
  · have : Wp q x y (k + 1) = Wm q x y k - ((q ^ 2 - q⁻¹ ^ 2) ^ 2)⁻¹ • qcomm q y (Gt q x y (k + 1)) := rfl
    rw [this, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ ht]; simp

theorem main (F A : Type) [Field F] [Ring A] [Algebra F A] (q : F) (x y : A) (h0 : q ≠ 0)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    DolanGrady q x y ↔ ∀ k l : ℕ, k ≤ 1 → l ≤ 1 → Rel q x y k l := by
  have h1 : q^2-1 ≠ 0 := sub_ne_zero.2 (hq 2 (by norm_num))
  have h2 : q^2+1 ≠ 0 := by
    intro h; apply hq 4 (by norm_num); linear_combination (q^2-1) * h
  have h3 : q^4+1 ≠ 0 := by
    intro h; apply hq 8 (by norm_num); linear_combination (q^4-1) * h
  have h4 : q^4+q^2+1 ≠ 0 := by
    intro h; apply hq 6 (by norm_num); linear_combination (q^2-1) * h
  have e1 := lM1 q x y h0 h1 h2 h3
  have e2 := lP1 q x y h0 h1 h2 h3
  have e3 := lG0 q x y h0 h1 h2 h3
  have e4 := lG1 q x y h0 h1 h2 h3
  have e5 := lT1 q x y h0 h1 h2 h3
  have e6 := lT2 q x y h0 h1 h2 h3
  have z1 : Wm q x y 0 = x := rfl
  have z2 : Wp q x y 0 = y := rfl
  constructor
  · rintro ⟨d1, d2⟩
    have d1 : D1 q x y = 0 := sub_eq_zero.2 d1
    have d2 : D2 q x y = 0 := sub_eq_zero.2 d2
    have a := r_a q x y h0 h1 h2 h3 h4
    have b := r_b q x y h0 h1 h2 h3 h4
    have c := r_c q x y h0 h1 h2 h3 h4
    have d := r_d q x y h0 h1 h2 h3 h4
    have e := r_e q x y h0 h1 h2 h3 h4
    have f := r_f q x y h0 h1 h2 h3 h4
    have g := r_g q x y h0 h1 h2 h3 h4
    have h := r_h q x y h0 h1 h2 h3 h4
    have i := r_i q x y h0 h1 h2 h3 h4
    have j := r_j q x y h0 h1 h2 h3 h4
    have k := r_k q x y h0 h1 h2 h3 h4
    have l := r_l q x y h0 h1 h2 h3 h4
    have d0 := r_d0 q x y h0 h1 h2 h3 h4
    have e0 := r_e0 q x y h0 h1 h2 h3 h4
    simp only [d1, d2, mul_zero, zero_mul, smul_zero, add_zero] at a b c d e f g h i j k l d0 e0
    rw [sub_eq_zero] at c d e d0 e0
    have t0 := auto q x y h0 h1 h2 0
    have t1 := auto q x y h0 h1 h2 1
    -- the single-index relations
    have p0 : brk x (Wp q x y 0) = brk (Wm q x y 0) y := rfl
    have p1 : brk x (Wp q x y 1) = brk (Wm q x y 1) y := by rw [e1, e2]; exact c
    have q0 : qcomm q x (G q x y 0) = qcomm q (Gt q x y (0 + 1)) x := by rw [e3, zero_add, e5]; exact d0
    have q1 : qcomm q x (G q x y 1) = qcomm q (Gt q x y (1 + 1)) x := by
      rw [e4, show (1 + 1 : ℕ) = 2 from rfl, e6]; exact d
    have r0 : qcomm q (G q x y 0) y = qcomm q y (Gt q x y (0 + 1)) := by rw [e3, zero_add, e5]; exact e0
    have r1 : qcomm q (G q x y 1) y = qcomm q y (Gt q x y (1 + 1)) := by
      rw [e4, show (1 + 1 : ℕ) = 2 from rfl, e6]; exact e
    have c' : brk x (eWp q x y) + brk y (eWm q x y) = 0 := by rw [c, cneg y]; abel
    intro k' l' hk hl
    have hk' : k' = 0 ∨ k' = 1 := by omega
    have hl' : l' = 0 ∨ l' = 1 := by omega
    have self : ∀ X Y : A, brk X Y + brk Y X = 0 := fun X Y => by rw [cneg X Y]; abel
    rcases hk' with rfl | rfl <;> rcases hl' with rfl | rfl
    · refine ⟨⟨p0, t0.1⟩, ⟨q0, t0.2.1⟩, ⟨r0, t0.2.2⟩, ⟨cself _, cself _⟩, self _ _, self _ _, self _ _, self _ _,
        self _ _, ⟨cself _, cself _⟩, self _ _⟩
    · refine ⟨⟨p0, t0.1⟩, ⟨q0, t0.2.1⟩, ⟨r0, t0.2.2⟩, ?_⟩
      simp only [zero_add, show (1 + 1 : ℕ) = 2 from rfl, e1, e2, e3, e4, e5, e6, z1, z2]
      exact ⟨⟨a, b⟩, c', f, g, h, i, ⟨j, k⟩, l⟩
    · refine ⟨⟨p1, t1.1⟩, ⟨q1, t1.2.1⟩, ⟨r1, t1.2.2⟩, ?_⟩
      simp only [zero_add, show (1 + 1 : ℕ) = 2 from rfl, e1, e2, e3, e4, e5, e6, z1, z2]
      exact ⟨⟨czero a, czero b⟩, cswap c', cswap f, cswap g, cswap h, cswap i, ⟨czero j, czero k⟩, cswap l⟩
    · refine ⟨⟨p1, t1.1⟩, ⟨q1, t1.2.1⟩, ⟨r1, t1.2.2⟩, ⟨cself _, cself _⟩, self _ _, self _ _, self _ _, self _ _,
        self _ _, ⟨cself _, cself _⟩, self _ _⟩
  · intro hR
    have h5 := (hR 0 1 (by norm_num) le_rfl).2.2.2.1
    rw [e1, e2, z1, z2, r_a q x y h0 h1 h2 h3 h4, r_b q x y h0 h1 h2 h3 h4] at h5
    have hc : (q^4) / ((q^2-1)^2 * (q^2+1)^2) ≠ 0 := 
      div_ne_zero (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2))
    exact ⟨sub_eq_zero.1 ((smul_eq_zero_iff_right hc).1 h5.1), sub_eq_zero.1 ((smul_eq_zero_iff_right hc).1 h5.2)⟩

end QOns

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_09860_c2.main := QOns.main
