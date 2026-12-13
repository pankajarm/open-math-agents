import OMAStatements.S_mo_492844
import Mathlib
-- Credit: @pankajarm

theorem rigidOMA (M : Type) (r : M → M → Prop) (hwf : WellFounded r)
    (hext : ∀ x y : M, (∀ z : M, r z x ↔ r z y) → x = y)
    (f : M ≃ M) (hf : ∀ x y : M, r (f x) (f y) ↔ r x y) (x : M) : f x = x := by
  induction x using hwf.induction with
  | _ x ih =>
    apply hext
    intro z
    constructor
    · intro hz
      have hw : r (f.symm z) x := by
        have := (hf (f.symm z) x).mp (by simpa using hz)
        exact this
      have hfw := ih _ hw
      have : z = f.symm z := by simpa using hfw
      rw [this]; exact hw
    · intro hz
      have := (hf z x).mpr hz
      rwa [ih z hz] at this

def notEquivOMA : Bool ≃ Bool where
  toFun := not
  invFun := not
  left_inv := fun b => Bool.not_not b
  right_inv := fun b => Bool.not_not b

theorem OMA.solution : type_of% @OMA.S_mo_492844.main := by
  refine ⟨rigidOMA, Bool, fun z x => z = x, ?_, ?_, notEquivOMA, ?_, true, ?_⟩
  · intro x y h; exact (h x).mp rfl
  · intro h; exact h.irrefl.irrefl true rfl
  · intro x y; simp [notEquivOMA]
  · simp [notEquivOMA]
