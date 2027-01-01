import OMAStatements.S_mo_266266_c2
open OMA.S_mo_266266_c2 Obj

private def startsA : {x : Obj} → Path a x → Prop
  | a, p => Cell Path.nil p ∧ (p ≠ Path.nil → Cell p Path.nil.F.G)
  | b, p => Cell Path.nil.F p ∧ Cell p Path.nil.F

private lemma fromA {x : Obj} (p : Path a x) : startsA p := by
  induction p with
  | nil => exact ⟨Cell.refl _, fun h => (h rfl).elim⟩
  | F p ih =>
    change Cell Path.nil p ∧ (p ≠ Path.nil → Cell p Path.nil.F.G) at ih
    refine ⟨Cell.postF ih.1, ?_⟩
    by_cases h : p = Path.nil
    · subst p
      exact Cell.refl _
    · exact (Cell.postF (ih.2 h)).trans (Cell.counit Path.nil.F)
  | G p ih =>
    change Cell Path.nil.F p ∧ Cell p Path.nil.F at ih
    exact ⟨(Cell.unit _).trans (Cell.postG ih.1), fun _ => Cell.postG ih.2⟩

private def startsB : {x : Obj} → Path b x → Prop
  | a, p => Cell Path.nil.G p ∧ Cell p Path.nil.G
  | b, p => Cell p Path.nil ∧ (p ≠ Path.nil → Cell Path.nil.G.F p)

private lemma fromB {x : Obj} (p : Path b x) : startsB p := by
  induction p with
  | nil => exact ⟨Cell.refl _, fun h => (h rfl).elim⟩
  | F p ih =>
    change Cell Path.nil.G p ∧ Cell p Path.nil.G at ih
    exact ⟨(Cell.postF ih.2).trans (Cell.counit _), fun _ => Cell.postF ih.1⟩
  | G p ih =>
    change Cell p Path.nil ∧ (p ≠ Path.nil → Cell Path.nil.G.F p) at ih
    refine ⟨?_, Cell.postG ih.1⟩
    by_cases h : p = Path.nil
    · subst p
      exact Cell.refl _
    · exact (Cell.unit Path.nil.G).trans (Cell.postG (ih.2 h))

private def empty {x : Obj} : {y : Obj} → Path x y → Prop
  | _, .nil => True
  | _, .F _ => False
  | _, .G _ => False

private lemma obstruction {x y : Obj} {p q : Path x y} (h : Cell p q) :
    (y = a → empty q → empty p) ∧ (y = b → empty p → empty q) := by
  induction h with
  | trans _ _ ih ik =>
    exact ⟨fun h => (ih.1 h) ∘ (ik.1 h), fun h => (ik.2 h) ∘ (ih.2 h)⟩
  | _ => simp [empty]

private lemma empty_eq {x : Obj} {p : Path x x} (h : empty p) : p = Path.nil := by
  cases p <;> simp_all [empty]

theorem OMA.solution : type_of% @OMA.S_mo_266266_c2.main := by
  constructor
  · intro p q
    constructor
    · rintro h rfl
      exact empty_eq ((obstruction h).1 rfl trivial)
    · intro h
      have hp : Cell Path.nil p ∧ (p ≠ Path.nil → Cell p Path.nil.F.G) := fromA p
      by_cases he : p = Path.nil
      · subst p
        exact (show Cell Path.nil q ∧ _ from fromA q).1
      · cases q with
        | nil => exact (he (h rfl)).elim
        | G r => exact (hp.2 he).trans (Cell.postG (show Cell Path.nil.F r ∧ _ from fromA r).1)
  constructor
  · intro p q
    constructor
    · rintro h rfl
      exact empty_eq ((obstruction h).2 rfl trivial)
    · intro h
      have hq : Cell q Path.nil ∧ (q ≠ Path.nil → Cell Path.nil.G.F q) := fromB q
      by_cases he : q = Path.nil
      · subst q
        exact (show Cell p Path.nil ∧ _ from fromB p).1
      · cases p with
        | nil => exact (he (h rfl)).elim
        | F r => exact (Cell.postF (show Cell Path.nil.G r ∧ _ from fromB r).2).trans (hq.2 he)
  · intro x
    constructor
    intro p q
    refine Quot.inductionOn p fun u => Quot.inductionOn q fun v => ?_
    cases x with
    | a =>
      exact (Quot.sound (show Cell Path.nil u ∧ _ from fromA u).1).symm.trans
        (Quot.sound (show Cell Path.nil v ∧ _ from fromA v).1)
    | b =>
      exact (Quot.sound (show Cell u Path.nil ∧ _ from fromB u).1).trans
        (Quot.sound (show Cell v Path.nil ∧ _ from fromB v).1).symm
