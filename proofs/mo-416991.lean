import OMAStatements.S_mo_416991
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_416991.main := by
  intro B R G U mul one inv res lift hassoc hone_l hone_r hinv_l hinv_r hres_one hres_mul
    c d _hc _hd
  constructor
  · rintro ⟨F, hlin, hnat, hcomp, _⟩
    have hF : ∀ t u x, F t u x = mul t (F t u (one t)) x := by
      intro t u x
      rw [← hlin, hone_l]
    refine ⟨fun t u => F t u (one t), ?_, ?_⟩
    · intro s t r u
      simp only
      rw [hnat, hres_one]
    · intro t u v
      simp only
      have := hcomp t u v (one t)
      rw [hone_r] at this
      rw [← hF, this]
  · rintro ⟨h, hnat, hcomp⟩
    refine ⟨fun t u x => mul t (h t u) x, ?_, ?_, ?_, ?_⟩
    · intro t u x y
      exact (hassoc _ _ _ _).symm
    · intro s t r u x
      simp only
      rw [hres_mul, hnat]
    · intro t u v x
      simp only
      rw [← hassoc, hcomp, hassoc]
    · intro t u
      refine ⟨fun x => mul t (inv t (h t u)) x, ?_, ?_⟩
      · intro x
        simp only
        rw [← hassoc, hinv_l, hone_l]
      · intro x
        simp only
        rw [← hassoc, hinv_r, hone_l]
