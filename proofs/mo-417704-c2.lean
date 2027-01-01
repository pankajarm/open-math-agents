import OMAStatements.S_mo_417704_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_417704_c2

theorem OMA.solution : type_of% @OMA.S_mo_417704_c2.main := by
  intro A _ f g
  have chain (t : A) : d₁ f g (d₂ f g t) = 0 := by
    dsimp [d₁,d₂]
    ring
  have unit (h : cotangentH1Zero f g) : ∃ a b, f*a + g*b = 1 := by
    obtain ⟨u,_,hu,_⟩ := h 1 0
    exact ⟨u.1,u.2,hu⟩
  have lift (a b : A) (e : f*a + g*b = 1) (t : A) :
      d₁ f g (a*t,b*t) = t := by
    dsimp [d₁]
    rw [← mul_assoc,← mul_assoc,← add_mul,e,one_mul]
  refine ⟨chain,⟨unit,?_⟩,?_⟩
  · rintro ⟨a,b,e⟩ x y
    exact ⟨_,_,lift a b e x,lift a b e y⟩
  · intro h
    obtain ⟨a,b,e⟩ := unit h
    refine ⟨fun z => ⟨_,lift a b e z⟩,?_,?_⟩
    · rintro ⟨x,y⟩
      constructor
      · intro t
        change f*x + g*y = 0 at t
        refine ⟨a*y - b*x,Prod.ext ?_ ?_⟩
        · change -g*(a*y - b*x) = x
          calc
            _ = (f*a+g*b)*x - a*(f*x+g*y) := by ring
            _ = x := by rw [e,t,mul_zero,sub_zero,one_mul]
        · change f*(a*y - b*x) = y
          calc
            _ = (f*a+g*b)*y - b*(f*x+g*y) := by ring
            _ = y := by rw [e,t,mul_zero,sub_zero,one_mul]
      · rintro ⟨z,hz⟩
        rw [← hz,chain]
    · let s : A × A → A := fun v => a*v.2 - b*v.1
      have inv (t : A) : s (d₂ f g t) = t := by
        dsimp [s,d₂]
        calc
          _ = (f*a + g*b)*t := by ring
          _ = t := by rw [e,one_mul]
      exact Function.LeftInverse.injective inv
