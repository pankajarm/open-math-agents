import OMAStatements.S_mo_332973
import Mathlib
-- Credit: @pankajarm

theorem OMA.helper_332973_points : OMA.S_mo_332973.points = 8 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_332973.main := by
  refine ⟨by decide, OMA.helper_332973_points, ?_⟩
  intro V W F G addV addW z o v w cup rankH rankW hF hv0 hz hcup hG hGo hGadd hwo hwadd hgen
    hH hW
  rw [OMA.helper_332973_points] at hF
  have hFF : ∀ x, F (F x) = v (-7) x := by
    intro x
    rw [hF x]
    have e : (8 : Int) - ((8 : Nat) : Int) = 0 := by norm_num
    rw [e, hv0, hz]
  have hGc : ∀ x y, G (cup x y) = w 49 (cup x y) := by
    intro x y
    rw [hG, hFF, hFF, hcup]
    norm_num
  refine ⟨?_, by omega⟩
  intro x
  obtain ⟨l, rfl⟩ := hgen x
  induction l with
  | nil => simp [hGo, hwo]
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [hGadd, hwadd, hGc, ih]
