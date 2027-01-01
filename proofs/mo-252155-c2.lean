import OMAStatements.S_mo_252155_c2
import Mathlib

namespace MO252155C2

open MvPolynomial OMA.S_mo_252155_c2

variable {K : Type} [Field K] [CharP K 2]

lemma two_eq : (2 : K) = 0 := CharTwo.two_eq_zero

lemma evF (t s : K) (p : Fin 3 → K) : eval p (F t s) =
    (t + s) * p 0 ^ 2 + t * s * p 0 * p 2 + t * (t ^ 2 + s ^ 2) * p 2 ^ 2
      + (s ^ 3 * p 1 ^ 2 + t ^ 3 * p 1 * p 2) := by
  simp only [F, map_sub, map_add, map_mul, map_pow, eval_C, eval_X]
  rw [CharTwo.sub_eq_add]

lemma ev0 (t s : K) (p : Fin 3 → K) : eval p (pderiv 0 (F t s)) = t * s * p 2 := by
  simp [F, pderiv_X]
  have h2 := (two_eq (K := K))
  linear_combination (t + s) * p 0 * h2

lemma ev1 (t s : K) (p : Fin 3 → K) : eval p (pderiv 1 (F t s)) = t ^ 3 * p 2 := by
  simp [F, pderiv_X]
  have h2 := (two_eq (K := K))
  linear_combination (-(p 2 * t ^ 3) - s ^ 3 * p 1) * h2

lemma ev2 (t s : K) (p : Fin 3 → K) : eval p (pderiv 2 (F t s)) = t * s * p 0 + t ^ 3 * p 1 := by
  simp [F, pderiv_X]
  have h2 := (two_eq (K := K))
  linear_combination (t * (t ^ 2 + s ^ 2) * p 2 - t ^ 3 * p 1) * h2


lemma fibre_sing (t s : K) (_hts : t ≠ 0 ∨ s ≠ 0) :
    (∃ p : Fin 3 → K, p ≠ 0 ∧ eval p (F t s) = 0 ∧ ∀ i, eval p (pderiv i (F t s)) = 0) ↔
      t * (t ^ 2 + t * s + s ^ 2) * (t ^ 3 + t * s ^ 2 + s ^ 3) = 0 := by
  have h2 := (two_eq (K := K))
  constructor
  · rintro ⟨p, hp0, hF, hd⟩
    have d1 := hd 1
    have d2 := hd 2
    rw [ev1] at d1
    rw [ev2] at d2
    rw [evF] at hF
    by_cases ht : t = 0
    · simp [ht]
    have hz : p 2 = 0 := by
      rcases mul_eq_zero.1 d1 with h | h
      · exact absurd (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h) ht
      · exact h
    rw [hz] at hF
    have e : s * p 0 + t ^ 2 * p 1 = 0 := by
      have : t * (s * p 0 + t ^ 2 * p 1) = 0 := by linear_combination d2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ht
      · exact h
    have key : p 1 ^ 2 * (t ^ 5 + t ^ 4 * s + s ^ 5) = 0 := by
      linear_combination s ^ 2 * hF - (t + s) * (s * p 0 - t ^ 2 * p 1) * e
    have hp1 : p 1 ≠ 0 := by
      intro h1
      rw [h1] at e hF
      have hs0 : s * p 0 = 0 := by linear_combination e
      have hp0' : p 0 = 0 := by
        rcases mul_eq_zero.1 hs0 with h | h
        · rw [h] at hF
          have : t * p 0 ^ 2 = 0 := by linear_combination hF
          rcases mul_eq_zero.1 this with h' | h'
          · exact absurd h' ht
          · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h'
        · exact h
      apply hp0
      funext i
      fin_cases i
      · exact hp0'
      · exact h1
      · exact hz
    have hq : t ^ 5 + t ^ 4 * s + s ^ 5 = 0 := by
      rcases mul_eq_zero.1 key with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hp1
      · exact h
    linear_combination t * hq + t * (t ^ 3 * s ^ 2 + t ^ 2 * s ^ 3 + t * s ^ 4) * h2
  · intro h
    by_cases ht : t = 0
    · refine ⟨![s, 1, 0], ?_, ?_, ?_⟩
      · intro hp
        have := congrFun hp 1
        simp at this
      · rw [evF]
        simp [ht]
        linear_combination s ^ 3 * h2
      · intro i
        match i with
        | 0 => rw [ev0]; simp
        | 1 => rw [ev1]; simp
        | 2 => rw [ev2]; simp [ht]
    · have h23 : (t ^ 2 + t * s + s ^ 2) * (t ^ 3 + t * s ^ 2 + s ^ 3) = 0 := by
        rcases mul_eq_zero.1 h with h' | h'
        · rcases mul_eq_zero.1 h' with h'' | h''
          · exact absurd h'' ht
          · rw [h'', zero_mul]
        · rw [h', mul_zero]
      have hq : t ^ 5 + t ^ 4 * s + s ^ 5 = 0 := by
        linear_combination h23 - (t ^ 3 * s ^ 2 + t ^ 2 * s ^ 3 + t * s ^ 4) * h2
      have hs : s ≠ 0 := by
        intro hs
        rw [hs] at hq
        apply ht
        have : t ^ 5 = 0 := by linear_combination hq
        exact pow_eq_zero_iff (n := 5) (by norm_num) |>.1 this
      refine ⟨![t ^ 2, s, 0], ?_, ?_, ?_⟩
      · intro hp
        have := congrFun hp 1
        simp at this
        exact hs this
      · rw [evF]
        simp
        linear_combination hq
      · intro i
        match i with
        | 0 => rw [ev0]; simp
        | 1 => rw [ev1]; simp
        | 2 =>
          rw [ev2]; simp
          linear_combination t ^ 3 * s * h2


end MO252155C2

theorem OMA.solution : type_of% @OMA.S_mo_252155_c2.main := by
  intro K _ _
  refine ⟨fun t s hts => MO252155C2.fibre_sing t s hts, ?_⟩
  have h2 : (2 : MvPolynomial (Fin 3) K) = 0 := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin 3) (R := K)) 2, CharTwo.two_eq_zero, map_zero]
  rw [OMA.S_mo_252155_c2.F]; simp
  linear_combination (-(MvPolynomial.X 0 * MvPolynomial.X 1) - MvPolynomial.X 1 ^ 2) * h2
