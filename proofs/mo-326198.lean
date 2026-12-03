import OMAStatements.S_mo_326198
import Mathlib

namespace OMA.W257

open OMA.S_mo_326198

theorem main' : ∀ (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L],
    IsLieStructure R L (UniversalEnvelopingAlgebra R L) (envelopingBracket R L) := by
  intro R L _ _ _
  letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
  letI : LieAlgebra R (UniversalEnvelopingAlgebra R L) := LieAlgebra.ofAssociativeAlgebra
  have hφ : ∀ x : L, toEnveloping R L (TensorAlgebra.ι R x) = UniversalEnvelopingAlgebra.ι R x :=
    fun _ => rfl
  have hl : ∀ (t : TensorAlgebra R L) (a : UniversalEnvelopingAlgebra R L),
      t • a = toEnveloping R L t * a := fun _ _ => rfl
  have hr : ∀ (t : TensorAlgebra R L) (a : UniversalEnvelopingAlgebra R L),
      MulOpposite.op t • a = a * toEnveloping R L t := fun _ _ => rfl
  have hb : ∀ x y : L, envelopingBracket R L x y =
      UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y -
        UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x := by
    intro x y
    change toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆) = _
    rw [hφ, LieHom.map_lie, Ring.lie_def]
  refine ⟨?_, ?_, ?_⟩
  · intro x; rw [hb, sub_self]
  · intro x y u v t
    rw [hl, hr, hb, hb, map_mul, map_mul, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul,
      hφ, hφ, hφ, hφ]
    noncomm_ring
  · intro x y z
    simp only [hl, hr, hb, hφ]
    noncomm_ring

end OMA.W257

theorem OMA.solution : type_of% @OMA.S_mo_326198.main := OMA.W257.main'
