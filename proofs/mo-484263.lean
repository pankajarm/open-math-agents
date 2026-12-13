import OMAStatements.S_mo_484263
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_484263.main := by
  intro G _ n
  refine ⟨?_, ?_, ?_⟩
  · intro y
    induction y using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨g, rfl⟩
  · intro H _ φ hH
    have hle : (powMonoidHom n : G →* G).range ≤ φ.ker := by
      rintro _ ⟨g, rfl⟩
      simp [MonoidHom.mem_ker, map_pow, hH]
    refine ⟨QuotientGroup.lift _ φ hle, fun g => rfl, ?_⟩
    intro ψ hψ
    ext g
    simpa using hψ g
  · intro K _ N
    refine ⟨QuotientGroup.map _ _ N ?_, fun g => rfl⟩
    rintro _ ⟨g, rfl⟩
    exact ⟨N g, by simp⟩
