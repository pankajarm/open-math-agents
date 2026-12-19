import OMAStatements.S_mo_362117
import Mathlib
-- Credit: @pankajarm

open Polynomial

namespace OMA.X266w1

open OMA.S_mo_362117

theorem coverEq : cover = fun w : ℂ => w ^ 2 := rfl

theorem derivCover (w : ℂ) : deriv cover w = 2 * w := by
  rw [coverEq]
  simp

theorem branchIff (z : ℂ) : branch z ↔ z = 0 := by
  constructor
  · rintro ⟨w, hw, hd⟩
    rw [derivCover] at hd
    have : w = 0 := by simpa using hd
    subst this
    rw [← hw, coverEq]
    simp
  · rintro rfl
    refine ⟨0, ?_, ?_⟩
    · simp [coverEq]
    · simp [derivCover]

theorem polyZero (P : ℂ[X]) (h : ∀ z, P.eval z = 0) : P = 0 :=
  Polynomial.funext (by simpa using h)

theorem sqrtEx (z : ℂ) : ∃ w : ℂ, cover w = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  exact ⟨w, hw⟩

theorem ABzero (r : ℂ[X]) (hr : r ≠ 0) (A B : ℂ[X])
    (h : ∀ w, A.eval (cover w) * gen r w + B.eval (cover w) = 0) : A = 0 ∧ B = 0 := by
  have hc : ∀ w, cover (-w) = cover w := fun w => by simp [coverEq]
  have hB : B = 0 := by
    apply polyZero
    intro z
    obtain ⟨w, rfl⟩ := sqrtEx z
    have h1 := h w
    have h2 := h (-w)
    unfold gen at h1 h2
    rw [hc] at h2
    linear_combination (h1 + h2) / 2
  refine ⟨?_, hB⟩
  have hArX : A * r * X = 0 := by
    apply polyZero
    intro z
    obtain ⟨w, rfl⟩ := sqrtEx z
    have h1 := h w
    have h2 := h (-w)
    unfold gen at h1 h2
    rw [hc] at h2
    simp only [eval_mul, eval_X]
    have this : eval (cover w) A * eval (cover w) r * w = 0 := by
      linear_combination (h1 - h2) / 2
    have hw2 : cover w = w * w := by simp [coverEq, sq]
    linear_combination w * this + (eval (cover w) A * eval (cover w) r) * hw2
  have : A * r = 0 := by
    rcases mul_eq_zero.mp hArX with h | h
    · exact h
    · exact absurd h X_ne_zero
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h hr

end OMA.X266w1

open OMA.S_mo_362117 in
theorem OMA.solution : type_of% @OMA.S_mo_362117.main := by
  refine ⟨?_, OMA.X266w1.branchIff, ?_, ?_⟩
  · intro w t
    rw [OMA.X266w1.coverEq]
    exact sq_eq_sq_iff_eq_or_eq_neg
  · intro r hr
    refine ⟨?_, ?_, OMA.X266w1.ABzero r hr, ?_⟩
    · intro w hw
      unfold gen
      field_simp
    · intro w
      unfold gen constantTerm
      have hw2 : cover w = w ^ 2 := rfl
      linear_combination (-1 : ℂ) * (eval (cover w) r) ^ 2 * hw2
    · intro z
      rw [OMA.X266w1.branchIff]
      unfold disc constantTerm
      constructor
      · intro h
        have : z * r.eval z ^ 2 = 0 := by linear_combination h / 4
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl h
        · exact Or.inr (pow_eq_zero_iff (by norm_num) |>.mp h)
      · rintro (h | h) <;> simp [h]
  · refine ⟨X_sub_C_ne_zero 1, ?_, ?_⟩
    · unfold disc constantTerm; simp
    · rw [OMA.X266w1.branchIff]; norm_num
