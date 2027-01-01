import OMAStatements.S_mo_488864_c2
import Mathlib

open CategoryTheory SimplexCategory Simplicial

namespace Y5_488864

theorem key (X : SimplexCategory ⥤ Type) (s : ∀ j, X.obj j) (hs : s ∈ X.sections)
    (n : SimplexCategory) (f : ⦋0⦌ ⟶ n) : s n = X.map f (s ⦋0⦌) := (hs f).symm

theorem vert_le (X : SimplexCategory ⥤ Type) (x : X.obj ⦋0⦌)
    (hx : X.map (δ (0 : Fin 2)) x = X.map (δ (1 : Fin 2)) x) (n : SimplexCategory)
    (a b : ⦋0⦌ ⟶ n) (hab : a.toOrderHom 0 ≤ b.toOrderHom 0) : X.map a x = X.map b x := by
  let g : ⦋1⦌ ⟶ ⦋n.len⦌ := mkOfLe (a.toOrderHom 0) (b.toOrderHom 0) hab
  have h1 : δ (1 : Fin 2) ≫ g = a := by
    rw [δ_one_eq_const, const_comp, eq_const_of_zero a]; rfl
  have h0 : δ (0 : Fin 2) ≫ g = b := by
    rw [δ_zero_eq_const, const_comp, eq_const_of_zero b]; rfl
  rw [← h1, ← h0, FunctorToTypes.map_comp_apply, FunctorToTypes.map_comp_apply, hx]

theorem vert (X : SimplexCategory ⥤ Type) (x : X.obj ⦋0⦌)
    (hx : X.map (δ (0 : Fin 2)) x = X.map (δ (1 : Fin 2)) x) (n : SimplexCategory)
    (a b : ⦋0⦌ ⟶ n) : X.map a x = X.map b x := by
  rcases le_total (a.toOrderHom 0) (b.toOrderHom 0) with h | h
  · exact vert_le X x hx n a b h
  · exact (vert_le X x hx n b a h).symm

end Y5_488864

theorem OMA.solution : type_of% @OMA.S_mo_488864_c2.main := by
  intro X
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rw [hs, hs]
  · intro s hs t ht h
    funext n
    rw [Y5_488864.key X s hs n (const _ n 0), Y5_488864.key X t ht n (const _ n 0), h]
  · intro x hx
    refine ⟨fun n => X.map (const ⦋0⦌ n 0) x, ?_, ?_⟩
    · intro n m f
      change X.map f (X.map (const ⦋0⦌ n 0) x) = X.map (const ⦋0⦌ m 0) x
      rw [← FunctorToTypes.map_comp_apply]
      exact Y5_488864.vert X x hx m _ _
    · change X.map (const ⦋0⦌ ⦋0⦌ 0) x = x
      rw [const_eq_id, FunctorToTypes.map_id_apply]
