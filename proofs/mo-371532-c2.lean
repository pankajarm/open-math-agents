import OMAStatements.S_mo_371532_c2
import Mathlib

open CategoryTheory

namespace DZ5
open Limits

noncomputable def grpRegEpi {G H : GrpCat.{0}} (f : G ⟶ H) (hf : Function.Surjective f) :
    RegularEpi f := by
  let K : GrpCat.{0} := GrpCat.of f.hom.ker
  refine
    { W := K
      left := GrpCat.ofHom f.hom.ker.subtype
      right := GrpCat.ofHom 1
      w := ?_
      isColimit := ?_ }
  · ext x
    simp [K]
    exact x.2
  · refine Cofork.IsColimit.mk' _ fun s => ?_
    have hker : f.hom.ker ≤ s.π.hom.ker := by
      intro x hx
      have := congrArg (fun m => m.hom ⟨x, hx⟩) s.condition
      simpa [K] using this
    let inv := Function.surjInv hf
    let L := MonoidHom.liftOfRightInverse f.hom inv (Function.rightInverse_surjInv hf) ⟨s.π.hom, hker⟩
    refine ⟨GrpCat.ofHom L, ?_, ?_⟩
    · ext x
      simp [L]
    · intro m hm
      ext y
      obtain ⟨x, rfl⟩ := hf y
      have := congrArg (fun m => m.hom x) hm
      simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply, Cofork.π_ofπ] at this
      simp [L, this]

theorem notIso_of_mono {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) [Mono f]
    (h : ¬ IsIso f) : ¬ IsRegularEpi f := by
  intro r
  exact h (isIso_of_regularEpi_of_mono f (IsRegularEpi.getStruct f))

theorem addMon_epi : Epi (AddMonCat.ofHom (Nat.castAddMonoidHom ℤ)) := by
  constructor
  intro Z g h hgh
  have h1 := congrArg (fun m => m.hom 1) hgh
  simp only [AddMonCat.hom_comp, AddMonCat.hom_ofHom, AddMonoidHom.coe_comp,
    Function.comp_apply, Nat.coe_castAddMonoidHom, Nat.cast_one] at h1
  apply AddMonCat.hom_ext
  exact AddMonoidHom.ext_int h1

theorem addMon_mono : Mono (AddMonCat.ofHom (Nat.castAddMonoidHom ℤ)) := by
  constructor
  intro Z g h hgh
  apply AddMonCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  have := congrArg (fun m => m.hom x) hgh
  simpa using this

theorem addMon_notIso : ¬ IsIso (AddMonCat.ofHom (Nat.castAddMonoidHom ℤ)) := by
  intro hi
  have := congrArg (fun m => m.hom (-1 : ℤ)) (IsIso.inv_hom_id (AddMonCat.ofHom (Nat.castAddMonoidHom ℤ)))
  simp only [AddMonCat.hom_comp, AddMonCat.hom_ofHom, AddMonoidHom.coe_comp, Function.comp_apply,
    Nat.coe_castAddMonoidHom, AddMonCat.hom_id, AddMonoidHom.id_apply] at this
  omega

theorem ring_epi : Epi (CommRingCat.ofHom (Int.castRingHom ℚ)) := by
  constructor
  intro Z g h _
  ext1
  exact RingHom.ext_rat _ _

theorem ring_mono : Mono (CommRingCat.ofHom (Int.castRingHom ℚ)) := by
  constructor
  intro Z g h hgh
  ext x
  have := congrArg (fun m => m.hom x) hgh
  simpa using this

theorem ring_notIso : ¬ IsIso (CommRingCat.ofHom (Int.castRingHom ℚ)) := by
  intro hi
  let e : ℤ ≃+* ℚ := (asIso (CommRingCat.ofHom (Int.castRingHom ℚ))).commRingCatIsoToRingEquiv
  let k : ℤ := e.symm (1 / 2)
  have h1 : e (2 * k) = e 1 := by
    rw [map_mul, RingEquiv.apply_symm_apply, map_one, map_ofNat]
    norm_num
  have h2 : 2 * k = 1 := e.injective h1
  omega

end DZ5

theorem OMA.solution : type_of% @OMA.S_mo_371532_c2.main := by
  refine ⟨fun G H f hf => ?_, ⟨DZ5.addMon_epi, ?_⟩, ⟨DZ5.ring_epi, ?_⟩⟩
  · exact isRegularEpi_of_regularEpi (DZ5.grpRegEpi f ((GrpCat.epi_iff_surjective f).mp hf))
  · have := DZ5.addMon_mono
    exact DZ5.notIso_of_mono _ DZ5.addMon_notIso
  · have := DZ5.ring_mono
    exact DZ5.notIso_of_mono _ DZ5.ring_notIso
