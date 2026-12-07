import OMAStatements.S_mo_371532
import Mathlib
open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_371532.main := by
  refine ⟨⟨fun {Z} g h hgh => ?_⟩, ?_⟩
  · ext x
    have := congrArg (fun k => k.hom x) hgh
    simpa using this
  · rintro ⟨hr⟩
    have : Epi (CommRingCat.ofHom (Int.castRingHom ℚ)) := ⟨fun {Z} g h _ => by
      ext1; exact RingHom.ext_rat _ _⟩
    have hi := isIso_of_regularMono_of_epi _ hr
    let e := inv (CommRingCat.ofHom (Int.castRingHom ℚ))
    have h4 : (2 : ℤ) * e.hom (1/2 : ℚ) = 1 := by
      have : e.hom ((2:ℚ) * (1/2)) = e.hom 1 := by norm_num
      rw [map_mul, map_one] at this
      have h5 : e.hom (2:ℚ) = 2 := map_ofNat _ 2
      rw [h5] at this; exact this
    omega
