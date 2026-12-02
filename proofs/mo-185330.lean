import OMAStatements.S_mo_185330
import Mathlib

namespace OMA.W207
open OMA.S_mo_185330

lemma s21 (x : Fin 2 → ℝ) : sigma 2 1 x = x 0 + x 1 := by
  rw [sigma, show (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0},{1}} from by decide]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

lemma s22 (x : Fin 2 → ℝ) : sigma 2 2 x = x 0 * x 1 := by
  rw [sigma, show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0,1}} from by decide]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

lemma s31 (x : Fin 3 → ℝ) : sigma 3 1 x = x 0 + x 1 + x 2 := by
  rw [sigma, show (Finset.univ : Finset (Fin 3)).powersetCard 1 = {{0},{1},{2}} from by decide]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

lemma s32 (x : Fin 3 → ℝ) : sigma 3 2 x = x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
  rw [sigma, show (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0,1},{0,2},{1,2}} from by decide]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

lemma s33 (x : Fin 3 → ℝ) : sigma 3 3 x = x 0 * x 1 * x 2 := by
  rw [sigma, show (Finset.univ : Finset (Fin 3)).powersetCard 3 = {{0,1,2}} from by decide]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

lemma s41 (x : Fin 4 → ℝ) : sigma 4 1 x = x 0 + x 1 + x 2 + x 3 := by
  rw [sigma, show (Finset.univ : Finset (Fin 4)).powersetCard 1 = {{0},{1},{2},{3}} from by decide]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

lemma s42 (x : Fin 4 → ℝ) : sigma 4 2 x = x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 := by
  rw [sigma, show (Finset.univ : Finset (Fin 4)).powersetCard 2 = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} from by decide]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

lemma s43 (x : Fin 4 → ℝ) : sigma 4 3 x = x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3 := by
  rw [sigma, show (Finset.univ : Finset (Fin 4)).powersetCard 3 = {{0,1,2},{0,1,3},{0,2,3},{1,2,3}} from by decide]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

lemma s44 (x : Fin 4 → ℝ) : sigma 4 4 x = x 0 * x 1 * x 2 * x 3 := by
  rw [sigma, show (Finset.univ : Finset (Fin 4)).powersetCard 4 = {{0,1,2,3}} from by decide]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

lemma z2 (x : Fin 2 → ℝ) : zeros 2 x = (if x 0 = 0 then 1 else 0) + (if x 1 = 0 then 1 else 0) := by
  rw [zeros, Finset.card_filter, Fin.sum_univ_two]

lemma z3 (x : Fin 3 → ℝ) : zeros 3 x = (if x 0 = 0 then 1 else 0) + (if x 1 = 0 then 1 else 0) + (if x 2 = 0 then 1 else 0) := by
  rw [zeros, Finset.card_filter, Fin.sum_univ_three]

lemma z4 (x : Fin 4 → ℝ) : zeros 4 x = (if x 0 = 0 then 1 else 0) + (if x 1 = 0 then 1 else 0) + (if x 2 = 0 then 1 else 0) + (if x 3 = 0 then 1 else 0) := by
  rw [zeros, Finset.card_filter, Fin.sum_univ_four]

lemma k42 (a b c d : ℝ) (h2 : a * b + a * c + a * d + b * c + b * d + c * d = 0)
    (h3 : a * b * c + a * b * d + a * c * d + b * c * d = 0) :
    a * b = 0 ∧ a * c = 0 ∧ a * d = 0 ∧ b * c = 0 ∧ b * d = 0 ∧ c * d = 0 := by
  have hS : (a*b)^2 + (a*c)^2 + (a*d)^2 + (b*c)^2 + (b*d)^2 + (c*d)^2 = 2 * (a*b*c*d) := by
    linear_combination (a * b + a * c + a * d + b * c + b * d + c * d) * h2
      - 2 * (a + b + c + d) * h3
  have hp : a*b*c*d = 0 := by
    nlinarith [sq_nonneg (a*b - c*d), sq_nonneg (a*b + c*d), sq_nonneg (a*c - b*d),
      sq_nonneg (a*c + b*d), sq_nonneg (a*d - b*c), sq_nonneg (a*d + b*c)]
  rw [hp, mul_zero] at hS
  have q1 : (a*b)^2 = 0 := by nlinarith [sq_nonneg (a*b), sq_nonneg (a*c), sq_nonneg (a*d), sq_nonneg (b*c), sq_nonneg (b*d), sq_nonneg (c*d)]
  have q2 : (a*c)^2 = 0 := by nlinarith [sq_nonneg (a*b), sq_nonneg (a*c), sq_nonneg (a*d), sq_nonneg (b*c), sq_nonneg (b*d), sq_nonneg (c*d)]
  have q3 : (a*d)^2 = 0 := by nlinarith [sq_nonneg (a*b), sq_nonneg (a*c), sq_nonneg (a*d), sq_nonneg (b*c), sq_nonneg (b*d), sq_nonneg (c*d)]
  have q4 : (b*c)^2 = 0 := by nlinarith [sq_nonneg (a*b), sq_nonneg (a*c), sq_nonneg (a*d), sq_nonneg (b*c), sq_nonneg (b*d), sq_nonneg (c*d)]
  have q5 : (b*d)^2 = 0 := by nlinarith [sq_nonneg (a*b), sq_nonneg (a*c), sq_nonneg (a*d), sq_nonneg (b*c), sq_nonneg (b*d), sq_nonneg (c*d)]
  have q6 : (c*d)^2 = 0 := by nlinarith [sq_nonneg (a*b), sq_nonneg (a*c), sq_nonneg (a*d), sq_nonneg (b*c), sq_nonneg (b*d), sq_nonneg (c*d)]
  exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp q1, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp q2,
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp q3, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp q4,
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp q5, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp q6⟩

lemma k31 (a b c : ℝ) (h1 : a + b + c = 0) (h2 : a * b + a * c + b * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hS : a^2 + b^2 + c^2 = 0 := by linear_combination (a + b + c) * h1 - 2 * h2
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

lemma k41 (a b c d : ℝ) (h1 : a + b + c + d = 0)
    (h2 : a * b + a * c + a * d + b * c + b * d + c * d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hS : a^2 + b^2 + c^2 + d^2 = 0 := by linear_combination (a + b + c + d) * h1 - 2 * h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

end OMA.W207

theorem OMA.solution : type_of% @OMA.S_mo_185330.main := by
  intro n hn k hk1 hk2 x
  have hc : (n = 2 ∧ k = 1) ∨ (n = 3 ∧ k = 1) ∨ (n = 3 ∧ k = 2) ∨ (n = 4 ∧ k = 1) ∨
      (n = 4 ∧ k = 2) ∨ (n = 4 ∧ k = 3) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [OMA.W207.s21, OMA.W207.s22, OMA.W207.z2]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases e0 : x 0 = 0 <;> by_cases e1 : x 1 = 0 <;> simp_all
    · intro h
      by_cases e0 : x 0 = 0 <;> by_cases e1 : x 1 = 0 <;> simp_all
  · rw [OMA.W207.s31, OMA.W207.s32, OMA.W207.z3]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨e0, e1, e2⟩ := OMA.W207.k31 _ _ _ h1 h2
      simp [e0, e1, e2]
    · intro h
      by_cases e0 : x 0 = 0 <;> by_cases e1 : x 1 = 0 <;> by_cases e2 : x 2 = 0 <;> simp_all
  · rw [OMA.W207.s32, OMA.W207.s33, OMA.W207.z3]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases e0 : x 0 = 0 <;> by_cases e1 : x 1 = 0 <;> by_cases e2 : x 2 = 0 <;> simp_all
    · intro h
      by_cases e0 : x 0 = 0 <;> by_cases e1 : x 1 = 0 <;> by_cases e2 : x 2 = 0 <;> simp_all
  · rw [OMA.W207.s41, OMA.W207.s42, OMA.W207.z4]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨e0, e1, e2, e3⟩ := OMA.W207.k41 _ _ _ _ h1 h2
      simp [e0, e1, e2, e3]
    · intro h
      by_cases e0 : x 0 = 0 <;> by_cases e1 : x 1 = 0 <;> by_cases e2 : x 2 = 0 <;>
        by_cases e3 : x 3 = 0 <;> simp_all
  · rw [OMA.W207.s42, OMA.W207.s43, OMA.W207.z4]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨f1, f2, f3, f4, f5, f6⟩ := OMA.W207.k42 _ _ _ _ h1 h2
      by_cases e0 : x 0 = 0 <;> by_cases e1 : x 1 = 0 <;> by_cases e2 : x 2 = 0 <;>
        by_cases e3 : x 3 = 0 <;> simp_all
    · intro h
      by_cases e0 : x 0 = 0 <;> by_cases e1 : x 1 = 0 <;> by_cases e2 : x 2 = 0 <;>
        by_cases e3 : x 3 = 0 <;> simp_all
  · rw [OMA.W207.s43, OMA.W207.s44, OMA.W207.z4]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases e0 : x 0 = 0 <;> by_cases e1 : x 1 = 0 <;> by_cases e2 : x 2 = 0 <;>
        by_cases e3 : x 3 = 0 <;> simp_all
    · intro h
      by_cases e0 : x 0 = 0 <;> by_cases e1 : x 1 = 0 <;> by_cases e2 : x 2 = 0 <;>
        by_cases e3 : x 3 = 0 <;> simp_all
