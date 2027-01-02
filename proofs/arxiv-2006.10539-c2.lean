import OMAStatements.S_arxiv_2006_10539_c2
import Mathlib.Init

open OMA.S_arxiv_2006_10539_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10539_c2.main := by
  intro A meet arr T U s assoc hb hi hp
  have arg (r : Nat → A) (x : A) (L : List Nat) :
      meet s (side meet U r x L) =
        side meet T (fun k => arr s (r k)) (meet s x) L := by
    induction L with
    | nil => rfl
    | cons k L ih =>
      simp only [side]
      rw [assoc, ih, hb]
  have translate (v r : Nat → A) (F : Test) :
      eval meet arr U v r F =
      eval meet arr T (fun i => meet s (v i)) (fun k => arr s (r k)) F := by
    induction F with
    | rel i L j M =>
      simp only [eval]
      rw [hi, arg, arg]
    | imp F G ihF ihG =>
      simp only [eval, ihF, ihG]
  constructor
  · intro F h v r
    rw [translate]
    exact hp _ (h _ _)
  · intro a b c h hT
    apply h
    apply hp
    unfold Montagna
    rw [hi, hi, assoc, assoc, hb]
    exact hT
