import OMAStatements.S_mo_157952_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_157952_c2

theorem OMA.solution : type_of% @OMA.S_mo_157952_c2.main := by
  have hi : Function.Involutive swapC := by
    intro x
    funext k
    unfold swapC
    cases e : x 0 <;> cases f : x 1 <;> cases k <;> simp [e, f]
  have law (F : X → X) (hF : Function.Involutive F) : booleanLaw F := by
    unfold booleanLaw plus
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y z
      rw [hF _, hF _]
      exact congrArg F (funext fun i => Bool.xor_assoc _ _ _)
    · intro x y
      exact congrArg F (funext fun i => Bool.xor_comm _ _)
    · intro x
      simp [hF _]
    · intro x
      simp
  have mass (F : X → X) (hF : Function.Involutive F)
      (μ : Set X → ℝ) (h : invariant F μ) :
      2 * μ (first F false) = 1 ∧ 4 * μ (second F false) = 1 := by
    obtain ⟨norm, splitM, ht⟩ := h
    have e := (ht (F fun _ => true)).1
    have d := (ht (F fun i => decide (i = 1))).2
    simp [first, second, plus, hF _] at e d
    unfold first second at *
    constructor <;> linarith
  refine ⟨hi, ?_, law id (fun _ => rfl), law swapC hi, ?_⟩
  · intro n x y h k hk
    unfold swapC
    rw [h 0 (by omega), h 1 (by omega)]
    split
    · cases k with
      | zero => rfl
      | succ j => exact h j (by omega)
    · split
      · exact h (k+1) (by omega)
      · exact h k (by omega)
  · rintro ⟨μ,h₁,h₂⟩
    have H := (mass id (fun _ => rfl) μ h₁).1
    have G := (mass swapC hi μ h₂).2
    have he : second swapC false = first id false := by
      ext x
      cases e : x 0 <;> cases f : x 1 <;> simp [first,second,swapC,e,f]
    rw [he] at G
    linarith
