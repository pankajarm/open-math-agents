import OMAStatements.S_mo_267728_c2
import Mathlib

namespace P5_mo_267728

open MvPolynomial OMA.S_mo_267728_c2

variable {K : Type} [Field K]

lemma cone_eval (a b : K) (p : Fin 3 → K) :
    eval p (cone a b) = p 1 ^ 2 * p 2 - p 0 ^ 3 - a * p 0 * p 2 ^ 2 - b * p 2 ^ 3 := by
  simp [cone]

lemma cone_d0 (a b : K) (p : Fin 3 → K) :
    eval p (pderiv 0 (cone a b)) = -(3 * p 0 ^ 2) - a * p 2 ^ 2 := by
  simp [cone, pderiv_X]
  try ring

lemma cone_d1 (a b : K) (p : Fin 3 → K) :
    eval p (pderiv 1 (cone a b)) = 2 * p 1 * p 2 := by
  simp [cone, pderiv_X]
  try ring

lemma cone_d2 (a b : K) (p : Fin 3 → K) :
    eval p (pderiv 2 (cone a b)) = p 1 ^ 2 - 2 * a * p 0 * p 2 - 3 * b * p 2 ^ 2 := by
  simp [cone, pderiv_X]
  try ring

lemma st_eval (a b : K) (p : Fin 3 → K) :
    eval p (strictTransform a b) = p 1 ^ 2 - p 0 ^ 3 - a * p 0 - b := by
  simp [strictTransform]

lemma st_d0 (a b : K) (p : Fin 3 → K) :
    eval p (pderiv 0 (strictTransform a b)) = -(3 * p 0 ^ 2) - a := by
  simp [strictTransform, pderiv_X]
  try ring

lemma st_d1 (a b : K) (p : Fin 3 → K) :
    eval p (pderiv 1 (strictTransform a b)) = 2 * p 1 := by
  simp [strictTransform, pderiv_X]
  try ring

lemma sing_iff (a b : K) (p : Fin 3 → K) :
    IsSingularPoint (cone a b) p ↔
      (p 1 ^ 2 * p 2 - p 0 ^ 3 - a * p 0 * p 2 ^ 2 - b * p 2 ^ 3 = 0 ∧
        -(3 * p 0 ^ 2) - a * p 2 ^ 2 = 0 ∧ 2 * p 1 * p 2 = 0 ∧
        p 1 ^ 2 - 2 * a * p 0 * p 2 - 3 * b * p 2 ^ 2 = 0) := by
  unfold IsSingularPoint
  rw [cone_eval]
  constructor
  · rintro ⟨h, hd⟩
    exact ⟨h, by rw [← cone_d0 a b p]; exact hd 0, by rw [← cone_d1 a b p]; exact hd 1,
      by rw [← cone_d2 a b p]; exact hd 2⟩
  · rintro ⟨h, h0, h1, h2⟩
    refine ⟨h, fun i => ?_⟩
    fin_cases i
    · rw [show ((⟨0, by omega⟩ : Fin 3)) = 0 from rfl, cone_d0]; exact h0
    · rw [show ((⟨1, by omega⟩ : Fin 3)) = 1 from rfl, cone_d1]; exact h1
    · rw [show ((⟨2, by omega⟩ : Fin 3)) = 2 from rfl, cone_d2]; exact h2

end P5_mo_267728

open MvPolynomial OMA.S_mo_267728_c2 P5_mo_267728 in
theorem OMA.solution : type_of% @OMA.S_mo_267728_c2.main := by
  intro K _ _ a b
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- if only the vertex is singular, the discriminant is nonzero
    intro H hD
    by_cases ha : a = 0
    · have hb : b = 0 := by
        subst ha
        have : 27 * b ^ 2 = 0 := by simpa using hD
        have : b ^ 2 = 0 := by
          rcases mul_eq_zero.mp this with h | h
          · norm_num at h
          · exact h
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have hp : IsSingularPoint (cone a b) ![0, 0, 1] := by
        rw [sing_iff]; subst ha; subst hb; simp
      have := (H _).mp hp
      have := congrFun this 2
      simp at this
    · set x0 : K := -3 * b / (2 * a)
      have hx : 2 * a * x0 = -3 * b := by
        simp only [x0]; field_simp
      have hq : 3 * x0 ^ 2 + a = 0 := by
        have e : (3 * x0 ^ 2 + a) * (4 * a ^ 2) = 3 * (2 * a * x0) ^ 2 + 4 * a ^ 3 := by ring
        have : (3 * x0 ^ 2 + a) * (4 * a ^ 2) = 0 := by
          rw [e, hx]; linear_combination hD
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exfalso; apply ha; have : a ^ 2 = 0 := by
            rcases mul_eq_zero.mp h with h' | h'
            · norm_num at h'
            · exact h'
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have hc : x0 ^ 3 + a * x0 + b = 0 := by
        have e : (x0 ^ 3 + a * x0 + b) * 3 = x0 * (3 * x0 ^ 2 + a) + (2 * a * x0) + 3 * b := by ring
        have : (x0 ^ 3 + a * x0 + b) * 3 = 0 := by rw [e, hq, hx]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h h3
      have hp : IsSingularPoint (cone a b) ![x0, 0, 1] := by
        rw [sing_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linear_combination -hc
        · linear_combination -hq
        · ring
        · linear_combination -hx
      have := congrFun ((H _).mp hp) 2
      simp at this
  · -- nonzero discriminant: only the vertex is singular
    intro hD p
    constructor
    · rw [sing_iff]
      rintro ⟨hF, h0, h1, h2'⟩
      by_cases hz : p 2 = 0
      · have hx : p 0 = 0 := by
          rw [hz] at h0
          have : 3 * p 0 ^ 2 = 0 := by linear_combination -h0
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h h3
          · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        have hy : p 1 = 0 := by
          rw [hz] at h2'
          have : p 1 ^ 2 = 0 := by linear_combination h2'
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
        funext i
        fin_cases i
        · exact hx
        · exact hy
        · exact hz
      · exfalso
        have hy : p 1 = 0 := by
          have : 2 * p 1 * p 2 = 0 := h1
          rcases mul_eq_zero.mp this with h | h
          · rcases mul_eq_zero.mp h with h' | h'
            · exact absurd h' h2
            · exact h'
          · exact absurd h hz
        rw [hy] at hF
        have ha : a * p 2 ^ 2 = -3 * p 0 ^ 2 := by linear_combination -h0
        have hb : b * p 2 ^ 3 = 2 * p 0 ^ 3 := by linear_combination -hF + p 0 * h0
        have e : (4 * a ^ 3 + 27 * b ^ 2) * p 2 ^ 6 =
            4 * (a * p 2 ^ 2) ^ 3 + 27 * (b * p 2 ^ 3) ^ 2 := by ring
        rw [ha, hb] at e
        have : (4 * a ^ 3 + 27 * b ^ 2) * p 2 ^ 6 = 0 := by rw [e]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact hD h
        · exact hz (pow_eq_zero_iff (n := 6) (by norm_num) |>.mp h)
    · rintro rfl
      rw [sing_iff]; simp
  · intro p
    rw [cone_eval, st_eval]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · intro hD p hp
    obtain ⟨hF, hd⟩ := hp
    have h0 := hd 0
    have h1 := hd 1
    rw [st_eval] at hF
    rw [st_d0] at h0
    rw [st_d1] at h1
    have hy : p 1 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h h2
      · exact h
    rw [hy] at hF
    have ha : a = -3 * p 0 ^ 2 := by linear_combination -h0
    have hb : b = 2 * p 0 ^ 3 := by linear_combination -hF + p 0 * h0
    apply hD
    rw [ha, hb]; ring
