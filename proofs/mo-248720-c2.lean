import OMAStatements.S_mo_248720_c2
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_248720_c2

private theorem orbitSlice {G B : Type} [Group G] (g : G) (b : B) :
    slice b = Quot.mk (orbit G B) (g,b) := by
  apply Quot.sound
  exact ⟨g, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_248720_c2.main := by
  intro G B _ hB0 U V hG hB
  obtain ⟨b₀⟩ := hB0
  refine ⟨⟨slice (G := G) b₀⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x g h
    apply mul_right_cancel (show g * x.1 = 1 * x.1 from ?_)
    rw [one_mul]
    exact congrArg Prod.fst h
  · intro b c h
    let base : Quot (orbit G B) → B := Quot.lift Prod.snd (by
      intro x y hxy
      obtain ⟨g,rfl⟩ := hxy
      rfl)
    exact congrArg base h
  · intro q
    refine Quot.inductionOn q ?_
    exact fun x => ⟨x.2, orbitSlice x.1 x.2⟩
  · intro W
    constructor
    · intro h
      apply hB
      intro b hb
      obtain ⟨A,D,_,hD,h1,hbD,hsub⟩ := h 1 b hb
      exact ⟨D,hD,hbD,fun c hc => hsub 1 c h1 hc⟩
    · intro h g b hb
      rw [← orbitSlice] at hb
      refine ⟨fun _ => True,fun c => W (slice c),hG,h,True.intro,hb,?_⟩
      intro a c _ hc
      rw [← orbitSlice]
      exact hc
