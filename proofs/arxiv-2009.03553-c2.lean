import OMAStatements.S_arxiv_2009_03553_c2
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2009_03553_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_03553_c2.main := by
  intro A B h j s t
  have f : (first A).1 = -moment 1 A ∧
      2*(first A).2 - (first A).1^2 = -moment 2 A := by
    induction A with
    | nil => simp [first,moment]
    | cons u l ih =>
      rcases u with ⟨z,e⟩
      simp only [first,moment,times,pow_one]
      constructor <;> linarith [ih.1,ih.2]
  have g : second B = (0,-moment 1 B) := by
    induction B with
    | nil => simp [second,moment]
    | cons u l ih =>
      rcases u with ⟨z,e⟩
      simp [second,moment,times,ih]
      ring
  simp only [product, g, times, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    constructor <;> linarith [f.1,f.2]
  · rintro ⟨e,q⟩
    have he : (first A).1 + (0+h) = s := by linarith [f.1]
    refine ⟨he, ?_⟩
    rw [← he] at q
    linarith [f.2]
