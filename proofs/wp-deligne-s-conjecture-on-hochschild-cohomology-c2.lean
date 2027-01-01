import OMAStatements.S_wp_deligne_s_conjecture_on_hochschild_cohomology_c2
import Mathlib.Tactic.Abel

open OMA.S_wp_deligne_s_conjecture_on_hochschild_cohomology_c2

theorem OMA.solution : type_of% @OMA.S_wp_deligne_s_conjecture_on_hochschild_cohomology_c2.main := by
  intro A _ a b f g B F
  refine ⟨rfl,fun _ => rfl,?_,fun _ _ => rfl,?_,?_,?_,?_⟩
  · intro x
    simp only [d0,d1,E10,E20,E11,map_sub]
    abel
  · intro x y
    simp only [d1,E11,E21,E12,map_add,map_sub]
    abel
  · intro x y
    have first (s t z : A) : F (s-t) z = F s z - F t z := by
      simp only [F,map_sub,AddMonoidHom.sub_apply]
    have second (z s t : A) : F z (s-t) = F z s - F z t := map_sub (B z) s t
    simp only [d0,d1,d2,E20,E30,E21,first,second,mul_sub,sub_mul]
    abel
  · intro h
    simp [E11,h]
  · intro h
    rw [E20,(h a).1,(h a).2,sub_self]
