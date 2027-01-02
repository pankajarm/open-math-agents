import OMAStatements.S_arxiv_2410_16217_c2
import Mathlib.Algebra.Ring.Hom.Defs

open OMA.S_arxiv_2410_16217_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16217_c2.main := by
  intro A B C D _ _ _ _ h p q hs ps qs
  constructor
  · constructor
    · intro incl
      let s : C → A := fun c => Classical.choose (ps c)
      have sec (c : C) : p (s c) = c := Classical.choose_spec (ps c)
      have respect (x y : A) (e : p x = p y) : q (h x) = q (h y) := by
        have z := incl (x-y) (by simp [e])
        simpa [sub_eq_zero] using z
      have lift (a : A) : q (h (s (p a))) = q (h a) := respect _ _ (sec _)
      let f : C →+* D := {
        toFun := fun c => q (h (s c))
        map_zero' := by simpa using lift 0
        map_one' := by simpa using lift 1
        map_add' := by
          intro x y
          simpa [sec] using lift (s x + s y)
        map_mul' := by
          intro x y
          simpa [sec] using lift (s x * s y) }
      refine ⟨f,lift,?_⟩
      intro g hg
      apply RingHom.ext
      intro c
      obtain ⟨a,rfl⟩ := ps c
      exact (hg a).trans (lift a).symm
    · rintro ⟨f,hf,_⟩ a ha
      rw [← hf,ha,map_zero]
  · intro f hf
    constructor
    · intro d
      obtain ⟨b,rfl⟩ := qs d
      obtain ⟨a,rfl⟩ := hs b
      exact ⟨p a,hf a⟩
    · constructor
      · intro inj a ha
        exact inj (by rw [hf,ha,map_zero])
      · intro back x y e
        obtain ⟨a,rfl⟩ := ps x
        obtain ⟨b,rfl⟩ := ps y
        rw [hf,hf] at e
        have u := back (a-b) (by simp [e])
        simpa [sub_eq_zero] using u
