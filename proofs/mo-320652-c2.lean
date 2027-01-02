import OMAStatements.S_mo_320652_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_320652_c2

variable {K : Type} [CommRing K]

private theorem telescope (v a : K × K) (vs : List (K × K)) :
    withRest v (normals a vs) = det v (normal a (finish a vs)) := by
  induction vs generalizing a with
  | nil => simp [withRest,normals,finish,det,normal]
  | cons b vs ih =>
    rw [normals,withRest,ih,finish]
    simp only [det,normal]
    ring

private theorem open_chain (a : K × K) (vs : List (K × K)) :
    shoelace a vs = det a (finish a vs) + fromNormals (normals a vs) := by
  induction vs generalizing a with
  | nil =>
    rw [shoelace,finish,normals,fromNormals]
    unfold det
    ring
  | cons b vs ih =>
    rw [shoelace,ih,normals,fromNormals,telescope,finish]
    simp only [det,normal]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_320652_c2.main := by
  intro K _ a vs hc
  rw [open_chain, hc]
  have ha : det a a = 0 := by unfold det; ring
  rw [ha,zero_add]
