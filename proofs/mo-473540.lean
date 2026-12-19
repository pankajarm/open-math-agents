import OMAStatements.S_mo_473540
import Mathlib
-- Credit: @pankajarm

namespace OMA.P473540
open CategoryTheory OMA.S_mo_473540

instance : Subsingleton Classes := ⟨fun a b => by
  induction a using Quot.ind; induction b using Quot.ind; rfl⟩

theorem part1 : ∃ M : Base, Nonempty (classesPresheaf ≅ yoneda.obj M) := by
  refine ⟨Discrete.mk (), ⟨NatIso.ofComponents (fun X => Equiv.toIso ?_) ?_⟩⟩
  · have : Subsingleton (classesPresheaf.obj X) := inferInstanceAs (Subsingleton Classes)
    have : Subsingleton ((yoneda.obj (Discrete.mk ())).obj X) :=
      inferInstanceAs (Subsingleton (X.unop ⟶ Discrete.mk ()))
    exact equivOfSubsingletonOfSubsingleton
      (fun _ => (eqToHom (by cases X.unop; rfl) : X.unop ⟶ Discrete.mk ()))
      (fun _ => (Quot.mk _ (SingleObj.star _) : Classes))
  · intro X Y f
    apply ConcreteCategory.hom_ext; intro a
    have : Subsingleton ((yoneda.obj (Discrete.mk ())).obj Y) :=
      inferInstanceAs (Subsingleton (Y.unop ⟶ Discrete.mk ()))
    exact Subsingleton.elim _ _

theorem part2 : ¬ fiberRepresented := by
  rintro ⟨E, ⟨α⟩⟩
  have key : ∀ a b : (yoneda.obj E).obj (Opposite.op E), a = b := by
    intro a b
    have ha : α.hom.app _ (α.inv.app _ a) = a := by
      simp
    have hb : α.hom.app _ (α.inv.app _ b) = b := by
      simp
    rw [← ha, ← hb]
    rfl
  have := key (show E ⟶ E from (1 : Multiplicative (ZMod 2)))
    (show E ⟶ E from (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)))
  have h1 : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by decide
  exact h1 this

end OMA.P473540

theorem OMA.solution : type_of% @OMA.S_mo_473540.main := ⟨OMA.P473540.part1, OMA.P473540.part2⟩
