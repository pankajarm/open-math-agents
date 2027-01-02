import OMAStatements.S_mo_343816_c2
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_343816_c2

variable {K : Type} [AddCommGroup K]

private theorem unique (u : Jet K) (hu : wave u) : u = evolve (u 0) (u 1) := by
  funext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k+2 =>
      funext i j
      rw [hu k i j, evolve, ih k (by omega)]

private theorem zeroJet (u : Jet K) (hu : wave u)
    (h0 : u 0 = (fun _ _ => 0)) (h1 : u 1 = (fun _ _ => 0)) :
    ∀ k i j, u k i j = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i j
    match k with
    | 0 => rw [h0]
    | 1 => rw [h1]
    | k+2 => rw [hu, ih k (by omega), ih k (by omega), add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_343816_c2.main := by
  intro K _
  constructor
  · intro f g h
    constructor
    · rintro ⟨u,hu,hf,hg,hh⟩
      rw [← hf,← hg,← unique u hu,hh]
    · intro he
      refine ⟨evolve f g,?_,rfl,rfl,he⟩
      intro k i j
      rw [evolve]
  · intro u hu h0 h1 n
    suffices ∀ k i j, along u n k i j = 0 from this 0 0 0
    induction n with
    | zero => exact zeroJet u hu h0 h1
    | succ n ih =>
      intro k i j
      simp only [along,ih,add_zero]
