import OMAStatements.S_mo_277644_c2
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_277644_c2

theorem OMA.solution : type_of% @OMA.S_mo_277644_c2.main := by
  intro G A _ _ ρ ℓ _ mulρ inj x hx
  let c : G → A := fun g => Classical.choose (hx g)
  have hc (g : G) : ℓ • c g = ρ g x - x := Classical.choose_spec (hx g)
  have cancel {a b : A} (h : ℓ • a = ℓ • b) : a = b := inj h
  refine ⟨c,⟨hc,?_,?_,?_⟩,?_⟩
  · intro g h
    apply cancel
    rw [nsmul_add,← map_nsmul,hc,hc,hc,mulρ,map_sub]
    abel
  · intro y d hd g
    apply cancel
    rw [hd,nsmul_add,hc,nsmul_sub,map_add,map_nsmul]
    abel
  · constructor
    · rintro ⟨y,hy⟩
      refine ⟨y,?_⟩
      intro g
      have e := hc g
      rw [hy,nsmul_sub,← map_nsmul] at e
      rw [map_sub]
      calc
        _ = x - ℓ • y + ((ρ g x - x) - (ρ g (ℓ • y) - ℓ • y)) := by abel
        _ = _ := by rw [e,sub_self,add_zero]
    · rintro ⟨y,hy⟩
      refine ⟨y,?_⟩
      intro g
      apply cancel
      rw [hc,nsmul_sub,← map_nsmul]
      have e := hy g
      rw [map_sub] at e
      calc
        _ = (ρ g x - ρ g (ℓ • y)) - x + ρ g (ℓ • y) := by abel
        _ = _ := by rw [e]; abel
  · intro d hd
    funext g
    exact cancel ((hd.1 g).trans (hc g).symm)
