import OMAStatements.S_mo_499572
import Mathlib
-- Credit: @pankajarm

namespace OMA.X499572

open OMA.S_mo_499572

theorem isGL_iff (A : Matrix (Fin 2) (Fin 2) ℤ) : IsGL2Z A ↔ A.det = 1 ∨ A.det = -1 := by
  constructor
  · rintro ⟨B, h1, _⟩
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact Int.eq_one_or_neg_one_of_mul_eq_one this
  · intro h
    have hd : A.det * A.det = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
    refine ⟨A.det • A.adjugate, ?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hd, one_smul]
    · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hd, one_smul]

theorem eta (A : Matrix (Fin 2) (Fin 2) ℤ) : ∃ a b c d : ℤ, A = !![a, b; c, d] :=
  ⟨_, _, _, _, Matrix.eta_fin_two A⟩

theorem mat_eq (a b c d e f g h : ℤ) :
    (!![a, b; c, d] = !![e, f; g, h]) ↔ (a = e ∧ b = f ∧ c = g ∧ d = h) := by
  constructor
  · intro H
    have h1 := congrFun (congrFun H 0) 0
    have h2 := congrFun (congrFun H 0) 1
    have h3 := congrFun (congrFun H 1) 0
    have h4 := congrFun (congrFun H 1) 1
    simp at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem r4 : rot4 = !![0, -1; 1, 0] := rfl
theorem r3 : rot3 = !![0, -1; 1, -1] := rfl
theorem r6 : rot6 = !![1, -1; 1, 0] := rfl
theorem rr : reflRect = !![1, 0; 0, -1] := rfl
theorem rh : reflRhomb = !![0, 1; 1, 0] := rfl
theorem one2 : (1 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, 1] := Matrix.one_fin_two
theorem neg2 (a b c d : ℤ) : -!![a, b; c, d] = !![-a, -b; -c, -d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem part1 : (rot2 * rot2 = 1 ∧
      rot4 * rot4 = rot2 ∧ rot4 ^ 4 = 1 ∧
      rot3 ^ 3 = 1 ∧ rot6 ^ 6 = 1 ∧ rot6 * rot6 = rot3 ∧
      reflRect * reflRect = 1 ∧ reflRhomb * reflRhomb = 1 ∧
      reflRect * rot4 * reflRect = -rot4 ∧
      reflRhomb * rot3 * reflRhomb = rot3 * rot3 ∧
      reflRhomb * rot6 * reflRhomb = -rot3) := by
  simp only [rot2, r4, r3, r6, rr, rh, one2, neg2, pow_succ, pow_zero, Matrix.mul_fin_two]
  norm_num


theorem c4 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot4 = rot4 * A) ↔ A = 1 ∨ A = -1 ∨ A = rot4 ∨ A = -rot4 := by
  obtain ⟨a, b, c, d, rfl⟩ := eta A
  rw [isGL_iff, Matrix.det_fin_two_of]
  simp only [r4, r3, r6, rr, rh, rot2, one2, neg2, Matrix.mul_fin_two, mat_eq]
  norm_num
  constructor
  · rintro ⟨hdet, hc⟩
    obtain ⟨rfl, rfl⟩ : c = -b ∧ a = d := by omega
    have hb1 : -1 ≤ b := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have hb2 : b ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have ha1 : -1 ≤ a := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have ha2 : a ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    interval_cases a <;> interval_cases b <;> omega
  · rintro (⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

theorem c3 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot3 = rot3 * A) ↔ A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3) := by
  obtain ⟨a, b, c, d, rfl⟩ := eta A
  rw [isGL_iff, Matrix.det_fin_two_of]
  simp only [r4, r3, r6, rr, rh, rot2, one2, neg2, Matrix.mul_fin_two, mat_eq]
  norm_num
  constructor
  · rintro ⟨hdet, hc⟩
    obtain ⟨rfl, rfl⟩ : c = -b ∧ d = a + b := by omega
    have hb1 : -1 ≤ b := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have hb2 : b ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have ha1 : -1 ≤ a := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have ha2 : a ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    interval_cases a <;> interval_cases b <;> omega
  · rintro (⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

theorem c6 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot6 = rot6 * A) ↔ A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3) := by
  obtain ⟨a, b, c, d, rfl⟩ := eta A
  rw [isGL_iff, Matrix.det_fin_two_of]
  simp only [r4, r3, r6, rr, rh, rot2, one2, neg2, Matrix.mul_fin_two, mat_eq]
  norm_num
  constructor
  · rintro ⟨hdet, hc⟩
    obtain ⟨rfl, rfl⟩ : c = -b ∧ d = a + b := by omega
    have hb1 : -1 ≤ b := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have hb2 : b ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have ha1 : -1 ≤ a := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have ha2 : a ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    interval_cases a <;> interval_cases b <;> omega
  · rintro (⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

theorem crect (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * reflRect = reflRect * A) ↔ A = 1 ∨ A = -1 ∨ A = reflRect ∨ A = -reflRect := by
  obtain ⟨a, b, c, d, rfl⟩ := eta A
  rw [isGL_iff, Matrix.det_fin_two_of]
  simp only [r4, r3, r6, rr, rh, rot2, one2, neg2, Matrix.mul_fin_two, mat_eq]
  norm_num
  constructor
  · rintro ⟨hdet, hc⟩
    obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := by omega
    have ha : a = 1 ∨ a = -1 := by
      rcases hdet with h | h
      · exact Int.eq_one_or_neg_one_of_mul_eq_one (by linarith)
      · exact Int.eq_one_or_neg_one_of_mul_eq_neg_one (by linarith)
    rcases ha with rfl | rfl <;> omega
  · rintro (⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

theorem crh (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * reflRhomb = reflRhomb * A) ↔ A = 1 ∨ A = -1 ∨ A = reflRhomb ∨ A = -reflRhomb := by
  obtain ⟨a, b, c, d, rfl⟩ := eta A
  rw [isGL_iff, Matrix.det_fin_two_of]
  simp only [r4, r3, r6, rr, rh, rot2, one2, neg2, Matrix.mul_fin_two, mat_eq]
  norm_num
  constructor
  · rintro ⟨hdet, hc⟩
    obtain ⟨rfl, rfl⟩ : b = c ∧ a = d := by omega
    have ha : a - b = 1 ∨ a - b = -1 := by
      rcases hdet with h | h
      · exact Int.eq_one_or_neg_one_of_mul_eq_one (v := a + b) (by linear_combination h)
      · exact Int.eq_one_or_neg_one_of_mul_eq_neg_one (v := a + b) (by linear_combination h)
    have hb : a + b = 1 ∨ a + b = -1 := by
      rcases hdet with h | h
      · exact Int.eq_one_or_neg_one_of_mul_eq_one (v := a - b) (by linear_combination h)
      · exact Int.eq_one_or_neg_one_of_mul_eq_neg_one (v := a - b) (by linear_combination h)
    have : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 := by omega
    obtain ⟨h1, h2, h3, h4⟩ := this
    interval_cases a <;> interval_cases b <;> omega
  · rintro (⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

theorem c4r (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot4 = rot4 * A ∧ A * reflRect = reflRect * A) ↔ A = 1 ∨ A = -1 := by
  obtain ⟨a, b, c, d, rfl⟩ := eta A
  rw [isGL_iff, Matrix.det_fin_two_of]
  simp only [r4, r3, r6, rr, rh, rot2, one2, neg2, Matrix.mul_fin_two, mat_eq]
  norm_num
  constructor
  · rintro ⟨hdet, hc⟩
    obtain ⟨rfl, rfl⟩ : c = -b ∧ a = d := by omega
    have hb1 : -1 ≤ b := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have hb2 : b ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have ha1 : -1 ≤ a := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have ha2 : a ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    interval_cases a <;> interval_cases b <;> omega
  · rintro (⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

theorem c3r (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot3 = rot3 * A ∧ A * reflRhomb = reflRhomb * A) ↔ A = 1 ∨ A = -1 := by
  obtain ⟨a, b, c, d, rfl⟩ := eta A
  rw [isGL_iff, Matrix.det_fin_two_of]
  simp only [r4, r3, r6, rr, rh, rot2, one2, neg2, Matrix.mul_fin_two, mat_eq]
  norm_num
  constructor
  · rintro ⟨hdet, hc⟩
    obtain ⟨rfl, rfl⟩ : c = -b ∧ d = a + b := by omega
    have hb1 : -1 ≤ b := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have hb2 : b ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have ha1 : -1 ≤ a := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have ha2 : a ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    interval_cases a <;> interval_cases b <;> omega
  · rintro (⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

theorem c6r (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ A * rot6 = rot6 * A ∧ A * reflRhomb = reflRhomb * A) ↔ A = 1 ∨ A = -1 := by
  obtain ⟨a, b, c, d, rfl⟩ := eta A
  rw [isGL_iff, Matrix.det_fin_two_of]
  simp only [r4, r3, r6, rr, rh, rot2, one2, neg2, Matrix.mul_fin_two, mat_eq]
  norm_num
  constructor
  · rintro ⟨hdet, hc⟩
    obtain ⟨rfl, rfl⟩ : c = -b ∧ d = a + b := by omega
    have hb1 : -1 ≤ b := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have hb2 : b ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have ha1 : -1 ≤ a := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    have ha2 : a ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
    interval_cases a <;> interval_cases b <;> omega
  · rintro (⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

set_option maxHeartbeats 2000000 in
theorem n4 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ (A * rot4 = rot4 * A ∨ A * rot4 = (-rot4) * A)) ↔ A = 1 ∨ A = -1 ∨ A = rot4 ∨ A = -rot4 ∨
          A = reflRect ∨ A = -reflRect ∨ A = reflRhomb ∨ A = -reflRhomb := by
  obtain ⟨a, b, c, d, rfl⟩ := eta A
  rw [isGL_iff, Matrix.det_fin_two_of]
  simp only [r4, r3, r6, rr, rh, rot2, one2, neg2, Matrix.mul_fin_two, mat_eq]
  norm_num
  constructor
  · rintro ⟨hdet, hc⟩
    rcases hc with hc | hc
    · obtain ⟨rfl, rfl⟩ : c = -b ∧ a = d := by omega
      have hb1 : -1 ≤ b := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      have hb2 : b ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      have ha1 : -1 ≤ a := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      have ha2 : a ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      interval_cases a <;> interval_cases b <;> revert hdet <;> norm_num
    · obtain ⟨rfl, rfl⟩ : b = c ∧ d = -a := by omega
      have hb1 : -1 ≤ b := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      have hb2 : b ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      have ha1 : -1 ≤ a := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      have ha2 : a ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      interval_cases a <;> interval_cases b <;> revert hdet <;> norm_num
  · rintro (⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

set_option maxHeartbeats 2000000 in
theorem n3 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (IsGL2Z A ∧ (A * rot3 = rot3 * A ∨ A * rot3 = (rot3 * rot3) * A)) ↔ A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3) ∨
          A = reflRhomb ∨ A = -reflRhomb ∨ A = rot3 * reflRhomb ∨ A = -(rot3 * reflRhomb) ∨
          A = rot3 * rot3 * reflRhomb ∨ A = -(rot3 * rot3 * reflRhomb) := by
  obtain ⟨a, b, c, d, rfl⟩ := eta A
  rw [isGL_iff, Matrix.det_fin_two_of]
  simp only [r4, r3, r6, rr, rh, rot2, one2, neg2, Matrix.mul_fin_two, mat_eq]
  norm_num
  constructor
  · rintro ⟨hdet, hc⟩
    rcases hc with hc | hc
    · obtain ⟨rfl, rfl⟩ : c = -b ∧ d = a + b := by omega
      have hb1 : -1 ≤ b := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      have hb2 : b ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      have ha1 : -1 ≤ a := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      have ha2 : a ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      interval_cases a <;> interval_cases b <;> revert hdet <;> norm_num
    · obtain ⟨rfl, rfl⟩ : c = a + b ∧ d = -a := by omega
      have hb1 : -1 ≤ b := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      have hb2 : b ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*a+b), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      have ha1 : -1 ≤ a := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      have ha2 : a ≤ 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg (2*b+a), sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
      interval_cases a <;> interval_cases b <;> revert hdet <;> norm_num
  · rintro (⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

theorem fp0 (t1 t2 : ℚ) (h0 : 0 ≤ t1) (h1 : t1 < 1) (h2 : 0 ≤ t2) (h3 : t2 < 1) :
    (∃ z1 z2 : ℤ, -2 * t1 = z1 ∧ -2 * t2 = z2) ↔ (t1 = 0 ∧ t2 = 0) ∨ (t1 = 1 / 2 ∧ t2 = 0) ∨
        (t1 = 0 ∧ t2 = 1 / 2) ∨ (t1 = 1 / 2 ∧ t2 = 1 / 2) := by
  constructor
  · rintro ⟨z1, z2, e1, e2⟩
    have a1 : (-3 : ℤ) < z1 := by exact_mod_cast (show ((-3 : ℤ) : ℚ) < z1 by push_cast; linarith)
    have a2 : z1 < 2 := by exact_mod_cast (show (z1 : ℚ) < ((2 : ℤ) : ℚ) by push_cast; linarith)
    have a3 : (-3 : ℤ) < z2 := by exact_mod_cast (show ((-3 : ℤ) : ℚ) < z2 by push_cast; linarith)
    have a4 : z2 < 2 := by exact_mod_cast (show (z2 : ℚ) < ((2 : ℤ) : ℚ) by push_cast; linarith)
    interval_cases z1 <;> interval_cases z2 <;> push_cast at e1 e2 <;>
      (first
        | (exfalso; linarith)
        | (left; constructor <;> linarith)
        | (right; left; constructor <;> linarith)
        | (right; right; left; constructor <;> linarith)
        | (right; right; right; constructor <;> linarith)
        | (right; right; constructor <;> linarith)
        | (right; constructor <;> linarith)
        | (constructor <;> linarith))
  · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩)
    · exact ⟨0, 0, by norm_num, by norm_num⟩
    · exact ⟨-1, 0, by norm_num, by norm_num⟩
    · exact ⟨0, -1, by norm_num, by norm_num⟩
    · exact ⟨-1, -1, by norm_num, by norm_num⟩

theorem fp1 (t1 t2 : ℚ) (h0 : 0 ≤ t1) (h1 : t1 < 1) (h2 : 0 ≤ t2) (h3 : t2 < 1) :
    (∃ z1 z2 : ℤ, -t1 - t2 = z1 ∧ t1 - t2 = z2) ↔ (t1 = 0 ∧ t2 = 0) ∨ (t1 = 1 / 2 ∧ t2 = 1 / 2) := by
  constructor
  · rintro ⟨z1, z2, e1, e2⟩
    have a1 : (-3 : ℤ) < z1 := by exact_mod_cast (show ((-3 : ℤ) : ℚ) < z1 by push_cast; linarith)
    have a2 : z1 < 2 := by exact_mod_cast (show (z1 : ℚ) < ((2 : ℤ) : ℚ) by push_cast; linarith)
    have a3 : (-3 : ℤ) < z2 := by exact_mod_cast (show ((-3 : ℤ) : ℚ) < z2 by push_cast; linarith)
    have a4 : z2 < 2 := by exact_mod_cast (show (z2 : ℚ) < ((2 : ℤ) : ℚ) by push_cast; linarith)
    interval_cases z1 <;> interval_cases z2 <;> push_cast at e1 e2 <;>
      (first
        | (exfalso; linarith)
        | (left; constructor <;> linarith)
        | (right; left; constructor <;> linarith)
        | (right; right; left; constructor <;> linarith)
        | (right; right; right; constructor <;> linarith)
        | (right; right; constructor <;> linarith)
        | (right; constructor <;> linarith)
        | (constructor <;> linarith))
  · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩)
    · exact ⟨0, 0, by norm_num, by norm_num⟩
    · exact ⟨-1, 0, by norm_num, by norm_num⟩

theorem fp2 (t1 t2 : ℚ) (h0 : 0 ≤ t1) (h1 : t1 < 1) (h2 : 0 ≤ t2) (h3 : t2 < 1) :
    (∃ z1 z2 : ℤ, -t1 - t2 = z1 ∧ t1 - 2 * t2 = z2) ↔ (t1 = 0 ∧ t2 = 0) ∨ (t1 = 1 / 3 ∧ t2 = 2 / 3) ∨ (t1 = 2 / 3 ∧ t2 = 1 / 3) := by
  constructor
  · rintro ⟨z1, z2, e1, e2⟩
    have a1 : (-3 : ℤ) < z1 := by exact_mod_cast (show ((-3 : ℤ) : ℚ) < z1 by push_cast; linarith)
    have a2 : z1 < 2 := by exact_mod_cast (show (z1 : ℚ) < ((2 : ℤ) : ℚ) by push_cast; linarith)
    have a3 : (-3 : ℤ) < z2 := by exact_mod_cast (show ((-3 : ℤ) : ℚ) < z2 by push_cast; linarith)
    have a4 : z2 < 2 := by exact_mod_cast (show (z2 : ℚ) < ((2 : ℤ) : ℚ) by push_cast; linarith)
    interval_cases z1 <;> interval_cases z2 <;> push_cast at e1 e2 <;>
      (first
        | (exfalso; linarith)
        | (left; constructor <;> linarith)
        | (right; left; constructor <;> linarith)
        | (right; right; left; constructor <;> linarith)
        | (right; right; right; constructor <;> linarith)
        | (right; right; constructor <;> linarith)
        | (right; constructor <;> linarith)
        | (constructor <;> linarith))
  · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩)
    · exact ⟨0, 0, by norm_num, by norm_num⟩
    · exact ⟨-1, -1, by norm_num, by norm_num⟩
    · exact ⟨-1, 0, by norm_num, by norm_num⟩

theorem fp3 (t1 t2 : ℚ) (h0 : 0 ≤ t1) (h1 : t1 < 1) (h2 : 0 ≤ t2) (h3 : t2 < 1) :
    (∃ z1 z2 : ℤ, -t2 = z1 ∧ t1 - t2 = z2) ↔ (t1 = 0 ∧ t2 = 0) := by
  constructor
  · rintro ⟨z1, z2, e1, e2⟩
    have a1 : (-3 : ℤ) < z1 := by exact_mod_cast (show ((-3 : ℤ) : ℚ) < z1 by push_cast; linarith)
    have a2 : z1 < 2 := by exact_mod_cast (show (z1 : ℚ) < ((2 : ℤ) : ℚ) by push_cast; linarith)
    have a3 : (-3 : ℤ) < z2 := by exact_mod_cast (show ((-3 : ℤ) : ℚ) < z2 by push_cast; linarith)
    have a4 : z2 < 2 := by exact_mod_cast (show (z2 : ℚ) < ((2 : ℤ) : ℚ) by push_cast; linarith)
    interval_cases z1 <;> interval_cases z2 <;> push_cast at e1 e2 <;>
      (first
        | (exfalso; linarith)
        | (left; constructor <;> linarith)
        | (right; left; constructor <;> linarith)
        | (right; right; left; constructor <;> linarith)
        | (right; right; right; constructor <;> linarith)
        | (right; right; constructor <;> linarith)
        | (right; constructor <;> linarith)
        | (constructor <;> linarith))
  · rintro (⟨rfl, rfl⟩)
    · exact ⟨0, 0, by norm_num, by norm_num⟩

theorem fp4 (t2 : ℚ) (h2 : 0 ≤ t2) (h3 : t2 < 1) :
    (∃ z2 : ℤ, -2 * t2 = z2) ↔ (t2 = 0 ∨ t2 = 1 / 2) := by
  constructor
  · rintro ⟨z2, e2⟩
    have a3 : (-3 : ℤ) < z2 := by exact_mod_cast (show ((-3 : ℤ) : ℚ) < z2 by push_cast; linarith)
    have a4 : z2 < 2 := by exact_mod_cast (show (z2 : ℚ) < ((2 : ℤ) : ℚ) by push_cast; linarith)
    interval_cases z2 <;> push_cast at e2 <;>
      (first
        | (exfalso; linarith)
        | (left; linarith)
        | (right; linarith))
  · rintro (rfl|rfl)
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩

theorem fp5 (t1 t2 : ℚ) (h0 : 0 ≤ t1) (h1 : t1 < 1) (h2 : 0 ≤ t2) (h3 : t2 < 1) :
    (∃ z1 z2 : ℤ, t2 - t1 = z1 ∧ t1 - t2 = z2) ↔ t1 = t2 := by
  constructor
  · rintro ⟨z1, z2, e1, e2⟩
    have a3 : (-1 : ℤ) < z2 := by exact_mod_cast (show ((-1 : ℤ) : ℚ) < z2 by push_cast; linarith)
    have a4 : z2 < 1 := by exact_mod_cast (show (z2 : ℚ) < ((1 : ℤ) : ℚ) by push_cast; linarith)
    interval_cases z2
    push_cast at e2
    linarith
  · rintro rfl
    exact ⟨0, 0, by simp, by simp⟩

end OMA.X499572

open OMA.S_mo_499572 OMA.X499572 in
theorem OMA.solution : type_of% @OMA.S_mo_499572.main := by
  refine ⟨part1, ⟨?_, c4, c3, c6, crect, crh, c4r, c3r, c6r⟩, ⟨n4, n3⟩, ?_⟩
  · intro A _
    simp [rot2]
  · intro t1 t2 h0 h1 h2 h3
    exact ⟨fp0 t1 t2 h0 h1 h2 h3, fp1 t1 t2 h0 h1 h2 h3, fp2 t1 t2 h0 h1 h2 h3,
      fp3 t1 t2 h0 h1 h2 h3, fp4 t2 h2 h3, fp5 t1 t2 h0 h1 h2 h3⟩
