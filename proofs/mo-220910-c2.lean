import OMAStatements.S_mo_220910_c2
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_220910_c2

theorem OMA.solution : type_of% @OMA.S_mo_220910_c2.main := by
  have tr (a x y : Fin 24) : red (x-a) (y-a) = red x y := by
    unfold red
    rw [sub_sub_sub_cancel_right]
  have tb (a x y : Fin 24) : blue (x-a) (y-a) = blue x y := by
    unfold blue
    rw [tr]
    by_cases h : x = y
    · simp [h]
    · have t : x-a ≠ y-a := fun e => h (by simpa using congrArg (fun z => z+a) e)
      rw [show (x-a != y-a) = true from bne_iff_ne.mpr t, show (x != y) = true from bne_iff_ne.mpr h]
  refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
  · have rr : ∀ b, red 0 b → ∀ c, red 0 c → red b c →
        ∀ d, red 0 d → red b d → red c d → False := by decide +kernel
    intro a b c d ab ac ad bc bd cd
    rw [← sub_self a] at rr
    exact rr (b-a) (by rwa [tr]) (c-a) (by rwa [tr]) (by rwa [tr])
      (d-a) (by rwa [tr]) (by rwa [tr]) (by rwa [tr])
  · have bb : ∀ b, blue 0 b → ∀ c, blue 0 c → blue b c →
        ∀ d, blue 0 d → blue b d → blue c d →
        ∀ e, blue 0 e → blue b e → blue c e → blue d e → False := by decide +kernel
    intro a b c d e ab ac ad ae bc bd be cd ce de
    rw [← sub_self a] at bb
    exact bb (b-a) (by rwa [tb]) (c-a) (by rwa [tb]) (by rwa [tb])
      (d-a) (by rwa [tb]) (by rwa [tb]) (by rwa [tb])
      (e-a) (by rwa [tb]) (by rwa [tb]) (by rwa [tb]) (by rwa [tb])
