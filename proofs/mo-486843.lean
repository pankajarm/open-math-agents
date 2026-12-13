import OMAStatements.S_mo_486843
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_486843
variable {K : Type*} [Field K]

theorem x211_comm (a b c d a' b' c' d' : K) :
    first a b c d * first a' b' c' d' = first a' b' c' d' * first a b c d := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [first, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

theorem x211_mem_of [CharZero K] (A : Mat K) (ht : A.trace = 0)
    (h1 : A * first 1 0 0 0 = first 1 0 0 0 * A)
    (h2 : A * first 0 0 0 1 = first 0 0 0 1 * A) : Member A := by
  have e1 : ∀ i j : Fin 5, (A * first 1 0 0 0 : Mat K) i j = (first 1 0 0 0 * A : Mat K) i j := fun i j => congrFun (congrFun h1 i) j
  have e2 : ∀ i j : Fin 5, (A * first 0 0 0 1 : Mat K) i j = (first 0 0 0 1 * A : Mat K) i j := fun i j => congrFun (congrFun h2 i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_five, Fin.forall_fin_succ, first] at e1 e2
  simp at e1 e2
  simp [Matrix.trace, Fin.sum_univ_five] at ht
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3⟩, f1, f2, f3⟩ := e1
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, k1, k2, k3, k4⟩ := e2
  have h0 : A 0 0 = 0 := by
    have : (5 : K) * A 0 0 = 0 := by linear_combination ht + 3 * a2 + 2 * b3 + c4 + g5
    simpa using this
  refine ⟨A 0 1, A 0 2, A 0 3, A 0 4, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [first]
  all_goals grind

theorem x211_max [CharZero K] : MaximalInSl (@Member K _) := by
  intro A
  constructor
  · rintro ⟨a, b, c, d, rfl⟩
    refine ⟨by simp [first, Matrix.trace, Fin.sum_univ_five], ?_⟩
    rintro B ⟨a', b', c', d', rfl⟩
    exact x211_comm _ _ _ _ _ _ _ _
  · rintro ⟨ht, h⟩
    exact x211_mem_of A ht (h _ ⟨1, 0, 0, 0, rfl⟩) (h _ ⟨0, 0, 0, 1, rfl⟩)

theorem x211_dual [CharZero K] : MaximalInSl (@DualMember K _) := by
  intro A
  constructor
  · intro hA
    obtain ⟨ht, h⟩ := (x211_max A.transpose).1 hA
    refine ⟨by rwa [Matrix.trace_transpose] at ht, ?_⟩
    intro B hB
    have := congrArg Matrix.transpose (h _ hB)
    simpa [Matrix.transpose_mul] using this.symm
  · rintro ⟨ht, h⟩
    have key : ∀ a b c d : K, A.transpose * first a b c d = first a b c d * A.transpose := by
      intro a b c d
      have hB : DualMember (first a b c d).transpose := by
        show Member _
        rw [Matrix.transpose_transpose]
        exact ⟨a, b, c, d, rfl⟩
      have := congrArg Matrix.transpose (h _ hB)
      simpa [Matrix.transpose_mul] using this.symm
    exact x211_mem_of _ (by rwa [Matrix.trace_transpose]) (key 1 0 0 0) (key 0 0 0 1)

theorem x211_nc [CharZero K] : ¬ ∃ P Q : Mat K, Q * P = 1 ∧
      ∀ A, Member A → ∃ B, Member B ∧ P * B.transpose = A * P := by
  rintro ⟨P, Q, hQP, h⟩
  obtain ⟨_, ⟨a, b, c, d, rfl⟩, h1⟩ := h _ ⟨1, 0, 0, 0, rfl⟩
  obtain ⟨_, ⟨a', b', c', d', rfl⟩, h2⟩ := h _ ⟨0, 0, 0, 1, rfl⟩
  have e1 : ∀ i j : Fin 5, (P * (first a b c d).transpose : Mat K) i j =
      (first 1 0 0 0 * P : Mat K) i j := fun i j => congrFun (congrFun h1 i) j
  have e2 : ∀ i j : Fin 5, (P * (first a' b' c' d').transpose : Mat K) i j =
      (first 0 0 0 1 * P : Mat K) i j := fun i j => congrFun (congrFun h2 i) j
  have q : ∀ i j : Fin 5, (Q * P : Mat K) i j = (1 : Mat K) i j := fun i j => by rw [hQP]
  have p13 := e1 0 3
  have p23 := e1 1 3
  have p33 := e1 2 3
  have p43 := e2 0 3
  have p14 := e1 0 4
  have p24 := e1 1 4
  have p34 := e1 2 4
  have p44 := e2 0 4
  have q33 := q 3 3
  have q44 := q 4 4
  have q34 := q 3 4
  simp [first, Matrix.mul_apply, Fin.sum_univ_five] at p13 p23 p33 p43 p14 p24 p34 p44 q33 q44 q34
  rw [← p13, ← p23, ← p33, ← p43] at q33
  rw [← p14, ← p24, ← p34, ← p44] at q44 q34
  simp only [mul_zero, add_zero] at q33 q44 q34
  have : (1 : K) = 0 := by
    linear_combination (-(Q 4 0 * P 0 4)) * q33 - q44 + (Q 4 0 * P 0 3) * q34
  exact one_ne_zero this

end OMA.S_mo_486843

open OMA.S_mo_486843 in
theorem OMA.solution : type_of% @OMA.S_mo_486843.main := by
  intro K _ _
  refine ⟨?_, ?_, x211_max, x211_dual, x211_nc⟩
  · decide
  · intro a b c d
    ext i j
    fin_cases i <;> fin_cases j <;> simp [first, second, order5]
