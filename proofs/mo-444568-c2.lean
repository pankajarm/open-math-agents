import OMAStatements.S_mo_444568_c2
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group

open OMA.S_mo_444568_c2

private def A : Equiv.Perm (Int × Int) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by simp
  right_inv p := by simp

private def B : Equiv.Perm (Int × Int) where
  toFun p := (p.1, p.2 + p.1)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp
  right_inv p := by simp

private theorem handleAction (p : Int × Int) :
    boundary [(A,B)] p = (p.1,p.2-1) := by
  change (p.1 - 1 + 1, p.2 - p.1 + (p.1-1)) = _
  apply Prod.ext <;> dsimp <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_444568_c2.main := by
  refine ⟨?_, ?_, A, B, ?_, ?_⟩
  · intro G _ a b xs
    constructor
    · rintro ⟨rel,h⟩
      have e := mul_left_cancel (h.trans (mul_one b).symm)
      exact ⟨e, by simpa [boundary, e] using rel⟩
    · rintro ⟨h,rel⟩
      simp [boundary,h,rel]
  · intro G _ x y
    constructor
    · constructor
      · rintro ⟨eq,e⟩
        exact ⟨e, by simpa [e] using eq⟩
      · rintro ⟨e,f⟩
        simp [e,f]
    · intro h k
      simp [twisted,h,k]
  · constructor
    · simp only [boundary]
      group
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      constructor
      · apply (mul_inv_eq_iff_eq_mul).mpr
        apply Equiv.ext
        intro q
        change boundary [(A,B)] (B q) = B (boundary [(A,B)] q)
        rw [handleAction, handleAction]
        change (q.1, q.2+q.1-1) = (q.1, q.2-1+q.1)
        apply Prod.ext <;> dsimp <;> omega
      · apply (mul_inv_eq_iff_eq_mul).mpr
        apply Equiv.ext
        intro q
        change boundary [(A,B)] (A q) = A (boundary [(A,B)] q)
        rw [handleAction, handleAction]
        rfl
  · intro e
    have h := handleAction (0,0)
    rw [e] at h
    exact (by decide : (0:Int) ≠ 0-1) (congrArg Prod.snd h)
