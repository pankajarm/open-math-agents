import OMAStatements.S_mo_504183
import Mathlib

open OMA.S_mo_504183

theorem OMA.solution : type_of% @OMA.S_mo_504183.main := by
  intro V n D Smooth Bounded G
  have h1 : ∀ P T : Kernel V, Transfer D P T ↔ P = T ∧ (∀ i, dx (D i) P = right (D i) P) := by
    intro P T
    constructor
    · intro h
      have e : P = T := h []
      refine ⟨e, fun i => ?_⟩
      have := h [i]
      rw [← e] at this
      exact this
    · rintro ⟨rfl, h⟩ a
      induction a with
      | nil => rfl
      | cons i is ih =>
        funext v u
        show dx (D i) (iter (fun i => dx (D i)) is P) v u = P v (D i (onTest D is u))
        rw [ih]
        exact congrFun (congrFun (h i) v) (onTest D is u)
  have h2 : Splits D Smooth Bounded G ↔
      ∃ P, Smooth (G - P) ∧ Bounded P ∧ ∀ i, dx (D i) P = right (D i) P := by
    constructor
    · rintro ⟨P, T, hs, hb, ht⟩
      obtain ⟨rfl, h⟩ := (h1 P T).1 ht
      exact ⟨P, hs, hb, h⟩
    · rintro ⟨P, hs, hb, h⟩
      exact ⟨P, P, hs, hb, (h1 P P).2 ⟨rfl, h⟩⟩
  refine ⟨h1, h2, ?_⟩
  intro L A Apart I g hsp i u
  obtain ⟨P, hs, _, hP⟩ := h2.1 hsp
  have hQ : ∀ v u, -(G - P) (D i (A v)) (L u) - (G - P) (A v) (D i (L u))
      = I v (L (D i u)) - I v (D i (L u)) := by
    intro v u
    have p : -P (D i (A v)) (L u) = P (A v) (D i (L u)) :=
      congrFun (congrFun (hP i) (A v)) (L u)
    have a : G (D i (A v)) (L u) = I (D i (A v)) u := g.rightInv _ _
    have b : G (A v) (D i (L u)) = I v (D i (L u)) := g.leftInv _ _
    have c : -I (D i (A v)) u = I v (L (D i u)) := (g.parts i (A v) u).trans (g.adj v (D i u))
    simp only [Pi.sub_apply]
    linarith
  have z := g.diagonal _ (g.stable _ hs i) (fun v u h => by
    rw [hQ, g.local₁ i v u h, g.local₂ i v u h, sub_zero])
  refine g.detects _ _ (fun v => ?_)
  have := z v u
  rw [hQ] at this
  linarith
