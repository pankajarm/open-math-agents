import OMAStatements.S_mo_412694_c2
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_412694_c2

theorem OMA.solution : type_of% @OMA.S_mo_412694_c2.main := by
  intro I Λ Arrow A ra hb ha
  obtain ⟨b, ib⟩ := hb
  constructor
  · intro i
    obtain ⟨a, ia⟩ := ha i
    refine ⟨fun s => b (fun n => a (s n)), ?_⟩
    intro s t h
    have he : (fun n => a (s n)) = (fun n => a (t n)) := ib h
    funext n
    exact ia (congrFun he n)
  · intro X rx out hn
    refine ⟨fun i => unfoldStream (out i), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j e x n
      induction n generalizing x with
      | zero => simp only [unfoldStream, hn]
      | succ n ih =>
        simp only [unfoldStream, hn]
        exact ih (out i x).2
    · intro i x
      simp only [unfoldStream]
    · intro i x n
      simp only [unfoldStream]
    · intro g hg
      funext i x n
      induction n generalizing x with
      | zero => rw [hg.2.1, unfoldStream]
      | succ n ih =>
        rw [hg.2.2, unfoldStream]
        exact ih (out i x).2
