import OMAStatements.S_mo_449300_c2
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.SchroederBernstein

open OMA.S_mo_449300_c2

theorem OMA.solution : type_of% @OMA.S_mo_449300_c2.main := by
  intro P hP D E Q q hq
  have lower : test P D E → ∃ j : ℝ → Q, Function.Injective j := by
    rintro ⟨p, hd, he⟩
    obtain ⟨f, hf, hp⟩ := hP p
    refine ⟨q ∘ f, ?_⟩
    intro x y h
    apply hf
    apply he _ _ (hp x) (hp y)
    exact (hq _ _ (hd _ (hp x)) (hd _ (hp y))).mpr h
  refine ⟨lower, ?_⟩
  intro s hs hreg
  have hinj : Function.Injective s := by
    intro u v h
    exact (hs u).2.symm.trans ((congrArg q h).trans (hs v).2)
  constructor
  · intro h
    obtain ⟨j, hj⟩ := lower h
    exact Function.Embedding.schroeder_bernstein hj hinj
  · rintro ⟨b, hb⟩
    obtain ⟨p, hp⟩ := hreg ⟨s ∘ b, hinj.comp hb.1, fun t => ⟨b t, rfl⟩⟩
    refine ⟨p, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, rfl⟩ := hp x hx
      exact (hs u).1
    · intro x y hx hy hxy
      obtain ⟨u, rfl⟩ := hp x hx
      obtain ⟨v, rfl⟩ := hp y hy
      have h := (hq _ _ (hs u).1 (hs v).1).mp hxy
      rw [(hs u).2, (hs v).2] at h
      exact congrArg s h
