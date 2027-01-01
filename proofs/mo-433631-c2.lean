import OMAStatements.S_mo_433631_c2
import Mathlib

namespace W4cMo433631

/-- Images of the two inclusions commute. -/
theorem images_commute {M N P : Type} [Monoid M] [Monoid N] [Monoid P] (h : M × N →* P)
    (a : M) (b : N) : h (a, 1) * h (1, b) = h (1, b) * h (a, 1) := by
  rw [← map_mul, ← map_mul]
  congr 1
  ext <;> simp

theorem perm_noncomm :
    (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap (0 : Fin 3) 1 := by
  decide

end W4cMo433631

open W4cMo433631 in
theorem OMA.solution : type_of% @OMA.S_mo_433631_c2.main := by
  refine ⟨?_, ?_⟩
  · intro M N P _ _ _ f g
    refine ⟨f.coprod g, ⟨MonoidHom.coprod_comp_inl f g, MonoidHom.coprod_comp_inr f g⟩, ?_⟩
    rintro h ⟨h1, h2⟩
    rw [← MonoidHom.coprod_unique h, h1, h2]
  · intro hall
    obtain ⟨h, h1, h2⟩ := hall (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
      (MonoidHom.id _) (MonoidHom.id _)
    have e1 : ∀ a, h (a, 1) = a := fun a => by
      have := DFunLike.congr_fun h1 a
      simpa using this
    have e2 : ∀ b, h (1, b) = b := fun b => by
      have := DFunLike.congr_fun h2 b
      simpa using this
    apply perm_noncomm
    have := images_commute h (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
    rwa [e1, e2] at this
