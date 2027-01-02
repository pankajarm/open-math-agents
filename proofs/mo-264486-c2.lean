import OMAStatements.S_mo_264486_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_264486_c2

theorem OMA.solution : type_of% @OMA.S_mo_264486_c2.main := by
  have incl : ∀ f, Cc f → Czero f := by
    rintro f ⟨k,h⟩ ε hε
    exact ⟨k, fun j hj => by simpa [h j hj] using hε⟩
  constructor
  · intro μ ν hμ hν
    constructor
    · intro compact f hf ε hε
      have he : 0 < ε/3 := by linarith
      obtain ⟨k, hk⟩ := hf _ he
      let g : Test := fun j => if j < k then f j else 0
      have hg : Cc g := ⟨k,fun j hj => if_neg (not_lt.mpr hj)⟩
      have close : ∀ j, |f j - g j| ≤ ε/3 := by
        intro j
        by_cases h : j < k
        · simpa [g, h] using he.le
        · simpa [g, h] using (hk j (not_lt.mp h)).le
      have hν' := abs_le.mp (hν f g hf (incl g hg) _ he.le close)
      obtain ⟨m, hm⟩ := compact g hg _ he
      refine ⟨m, ?_⟩
      intro j hj
      have hμ' := abs_le.mp (hμ j f g hf (incl g hg) _ he.le close)
      have hmid := abs_lt.mp (hm j hj)
      apply abs_lt.mpr
      constructor <;> linarith
    · exact fun h f hf => h f (incl f hf)
  · constructor
    · intro f hf ε hε
      simpa using hf ε hε
    · intro h
      obtain ⟨k, hk⟩ := h (fun _ => 1) (by simp) 1 zero_lt_one
      simpa using hk k le_rfl
