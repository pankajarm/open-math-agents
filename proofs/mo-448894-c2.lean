import OMAStatements.S_mo_448894_c2
import Mathlib.CategoryTheory.Functor.Basic

open OMA.S_mo_448894_c2

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_448894_c2.main := by
  intro J C D _ _ _ o s init F L p hp H
  obtain ⟨nat, lim⟩ := hp
  have compatible (i j : J) (u : i ⟶ j) :
      F.map (s i) ≫ F.map u = F.map (s j) := by
    rw [← F.map_comp, ← init j (s i ≫ u)]
  obtain ⟨r, hr, _⟩ := lim (F.obj o) (fun j => F.map (s j)) compatible
  have retr : p o ≫ r = 𝟙 L := by
    obtain ⟨h, _, unique⟩ := lim L p nat
    have a : p o ≫ r = h := by
      apply unique
      intro j
      rw [Category.assoc, hr, nat]
    have b : 𝟙 L = h := by
      apply unique
      intro j
      exact Category.id_comp _
    exact a.trans b.symm
  constructor
  · intro i j u
    change H.map (p i) ≫ H.map (F.map u) = H.map (p j)
    rw [← H.map_comp, nat]
  · intro X q hq
    refine ⟨q o ≫ H.map r, ?_, ?_⟩
    · intro j
      rw [Category.assoc, ← H.map_comp, hr]
      exact hq o j (s j)
    · intro h hh
      rw [← hh o, Category.assoc, ← H.map_comp, retr, H.map_id, Category.comp_id]
