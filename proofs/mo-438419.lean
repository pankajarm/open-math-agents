import OMAStatements.S_mo_438419
import Mathlib

namespace OMA.W3016

open CategoryTheory CategoryTheory.Limits Simplicial SSet

universe u

theorem noSimp {m : SimplexCategoryᵒᵖ}
    (x : (Limits.pullback (horn.{u} 1 0).ι (horn.{u} 1 1).ι).obj m) : False := by
  have hc := congr_arg (fun F => F.app m x) (Limits.pullback.condition
    (f := (horn.{u} 1 0).ι) (g := (horn.{u} 1 1).ι))
  simp only [NatTrans.comp_app, types_comp_apply] at hc
  set a := (Limits.pullback.fst (horn.{u} 1 0).ι (horn.{u} 1 1).ι).app m x with ha
  set c := (Limits.pullback.snd (horn.{u} 1 0).ι (horn.{u} 1 1).ι).app m x with hcc
  have h1 := a.2
  have h2 := c.2
  have hac : a.1 = c.1 := hc
  rw [mem_horn_iff] at h1 h2
  rw [hac] at h1
  set s := c.1
  have hr : stdSimplex.asOrderHom s 0 ∈ Set.range (stdSimplex.asOrderHom s) := ⟨0, rfl⟩
  generalize stdSimplex.asOrderHom s 0 = r at hr
  fin_cases r
  · apply h2
    rw [Set.eq_univ_iff_forall]
    intro z
    fin_cases z
    · exact Or.inl hr
    · exact Or.inr rfl
  · apply h1
    rw [Set.eq_univ_iff_forall]
    intro z
    fin_cases z
    · exact Or.inr rfl
    · exact Or.inl hr

theorem aux : ¬ (∀ (X M : SSet.{u}) (φ : M ⟶ X) {A B : Over X} (f : A ⟶ B),
    SSet.anodyneExtensions f.left → SSet.anodyneExtensions ((Over.pullback φ).map f).left) := by
  intro h
  have hg := h Δ[1] (horn.{u} 1 1) (horn.{u} 1 1).ι (A := Over.mk (horn.{u} 1 0).ι)
    (B := Over.mk (𝟙 _)) (Over.homMk (horn.{u} 1 0).ι (by simp))
    (anodyneExtensions.horn_ι 0)
  set g := ((Over.pullback (horn.{u} 1 1).ι).map
    (Over.homMk (U := Over.mk (horn.{u} 1 0).ι) (V := Over.mk (𝟙 Δ[1]))
      (horn.{u} 1 0).ι (by simp))).left with hgdef
  have hP : ∀ m (x : ((Over.pullback (horn.{u} 1 1).ι).obj (Over.mk (horn.{u} 1 0).ι)).left.obj m),
      False := fun m x => noSimp x
  have hJ : modelCategoryQuillen.J.rlp g := by
    intro _ _ i hi
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    constructor
    intro t b sq
    obtain ⟨j, hj⟩ := exists_ne k
    exact (hP _ (t.app _ (horn.face k j hj))).elim
  rw [anodyneExtensions_eq_llp_rlp] at hg
  have hl := hg g hJ
  have sq : CommSq (𝟙 _) g g (𝟙 _) := ⟨by simp⟩
  let q : (horn.{u} 1 1 : SSet.{u}) ⟶
      ((Over.pullback (horn.{u} 1 1).ι).obj (Over.mk (𝟙 Δ[1]))).left :=
    Limits.pullback.lift (horn.{u} 1 1).ι (𝟙 _) (by simp)
  exact hP _ ((q ≫ sq.lift).app _ (horn.face (1 : Fin 2) 0 (by decide)))

end OMA.W3016

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438419.main) := OMA.W3016.aux
