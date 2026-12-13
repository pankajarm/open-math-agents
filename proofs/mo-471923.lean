import OMAStatements.S_mo_471923
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_471923.main := by
  intro C _
  refine ⟨fun {X Y} i _ => ⟨by simp, ⟨Fork.IsLimit.mk _ (fun s => s.ι ≫ retraction i) ?_ ?_⟩⟩, ?_⟩
  · intro s
    have := s.condition
    simp only [Fork.ι_ofι, Category.assoc]
    simpa using this.symm
  · intro s m hm
    rw [← cancel_mono i, Category.assoc]
    simp only [Fork.ι_ofι] at hm
    rw [hm]
    have := s.condition
    simpa using this
  · intro X Y Z i f g h ⟨hl⟩
    have hmono : Mono i := mono_of_isLimit_fork hl
    refine ⟨hmono, ?_⟩
    intro A B e _ u v huv
    have hvf : v ≫ f = v ≫ g := by
      rw [← cancel_epi e, ← Category.assoc, huv, Category.assoc, h, ← Category.assoc,
        ← huv, Category.assoc]
    obtain ⟨d, hd⟩ := Fork.IsLimit.lift' hl v hvf
    simp only [Fork.ι_ofι] at hd
    refine ⟨d, ⟨?_, hd⟩, ?_⟩
    · rw [← cancel_mono i, Category.assoc, hd, huv]
    · rintro d' ⟨_, h2⟩
      rw [← cancel_mono i, h2, hd]
