import OMAStatements.S_mo_181100_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_181100_c2

theorem OMA.solution : type_of% @OMA.S_mo_181100_c2.main := by
  intro Ω P X M a r total add dom inv hit miss b u
  let S := fun w => M w < a ∧ X w ≤ b
  let H := fun w => a ≤ M w ∧ X w ≤ u
  let T := fun w => 2*a-u ≤ X w
  let L := fun w => X w < 2*a-u
  have ua : u ≤ a := min_le_left _ _
  have split : P (fun w => X w ≤ u) = P S + P H := by
    rw [← add S H (fun _ h => not_lt_of_ge h.2.1 h.1.1)]
    congr 1
    funext w
    apply propext
    constructor
    · intro hw
      rcases lt_or_ge (M w) a with h|h
      · exact .inl ⟨h,le_trans hw (min_le_right _ _)⟩
      · exact .inr ⟨h,hw⟩
    · rintro (h|h)
      · exact le_min (le_trans (dom w) h.1.le) h.2
      · exact h.2
  have refl : P H = P T := by
    rw [← inv T]
    congr 1
    funext w
    apply propext
    unfold H T
    rcases lt_or_ge (M w) a with h|h
    · rw [miss w h]
      have t := dom w
      constructor
      · exact fun z => (not_lt_of_ge z.1 h).elim
      · intro z
        exfalso
        linarith
    · rw [hit w h, and_iff_right h]
      constructor <;> intro <;> linarith
  have complement := add L T (fun _ h => not_lt_of_ge h.2 h.1)
  have allE : (fun w => L w ∨ T w) = (fun _ => True) :=
    funext fun w => propext ⟨fun _ => trivial,fun _ => lt_or_ge _ _⟩
  rw [allE, total] at complement
  change P S = P (fun w => X w ≤ u) + P L - 1
  linarith
