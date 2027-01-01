import OMAStatements.S_mo_486074_c2
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Nat.Defs

open OMA.S_mo_486074_c2

private theorem imageCriterion (M : Type) [Monoid M] :
    inImage M ↔ ∀ x y : M, x * y = y * x := by
  constructor
  · rintro ⟨C, _, ⟨e⟩⟩ x y
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, mul_comm a b]
  · intro h
    let : CommMonoid M := { (inferInstance : Monoid M) with mul_comm := h }
    exact ⟨M, inferInstance, ⟨MulEquiv.refl M⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_486074_c2.main := by
  classical
  refine ⟨?_, ?_, imageCriterion, ?_⟩
  · intro M N _ _ f g h
    exact DFunLike.coe_injective (congrArg Subtype.val h)
  · intro M _
    constructor
    · intro surj
      let g : M → ℕ := fun x => if x = 1 then 1 else 2
      obtain ⟨f, hf⟩ := surj ⟨g, by simp [g]⟩
      have h (z : M) : f z = g z := congrFun (congrArg Subtype.val hf) z
      have only (x : M) : x = 1 := by
        by_contra hx
        have hm := map_mul f x x
        rw [h, h] at hm
        by_cases hxx : x * x = 1 <;> simp [g, hx, hxx] at hm
      exact ⟨fun x y => (only x).trans (only y).symm⟩
    · intro hs g
      refine ⟨1, Subtype.ext (funext fun x => ?_)⟩
      rw [hs.elim x 1]
      exact (map_one (1 : M →* ℕ)).trans g.property.symm
  · intro h
    have hc := (imageCriterion _).mp h (fun _ => true) (fun _ => false)
    have bad : true = false := congrFun hc true
    contradiction
