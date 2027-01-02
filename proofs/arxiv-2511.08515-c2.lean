import OMAStatements.S_arxiv_2511_08515_c2
open OMA.S_arxiv_2511_08515_c2

namespace OccurrenceDual
variable {X C V : Type} {D : Diagram X C V} {mark : X → Prop}

private theorem rawEval (b : Bool) (a : V → Prop) :
    eval (raw D b) a ↔ ∀ x, D.side x = b → ∃ y, D.clause x = D.clause y ∧ a (D.varOf y) := by
  constructor
  · intro e x hx
    obtain ⟨v,⟨y,hy,rfl⟩,ha⟩ := e x hx
    exact ⟨y,hy,ha⟩
  · intro h x hx
    obtain ⟨y,hy,ha⟩ := h x hx
    exact ⟨D.varOf y,⟨y,hy,rfl⟩,ha⟩

private theorem dualEval (a : V → Prop) :
    (¬eval (raw D true) (fun v => ¬a v)) ↔
      ∃ x, D.side x = true ∧ ∀ y, D.clause x = D.clause y → a (D.varOf y) := by
  rw [rawEval]
  simp

private theorem witness (good : Good D) :
    Gamma D mark ↔ ∃ a : V → Prop,
      ¬ ((¬eval (raw D true) (fun v => ¬(forced D mark v ∨ a v))) ↔
        eval (raw D false) (fun v => forced D mark v ∨ a v)) := by
  constructor
  · rintro ⟨U,pin,_,coherent,fail⟩
    let a (v : V) := ∃ x, U x ∧ D.varOf x = v
    have key (y : X) : (forced D mark (D.varOf y) ∨ a (D.varOf y)) ↔ U y := by
      constructor
      · rintro (⟨x,hx,h⟩ | ⟨x,hx,h⟩)
        · exact (coherent x y h).mp (pin x hx)
        · exact (coherent x y h).mp hx
      · exact fun h => .inr ⟨y,h,rfl⟩
    refine ⟨a,?_⟩
    rw [dualEval (fun v => forced D mark v ∨ a v), rawEval]
    simp only [key]
    exact fail
  · rintro ⟨a,fail⟩
    rw [dualEval (fun v => forced D mark v ∨ a v), rawEval] at fail
    refine ⟨fun y => forced D mark (D.varOf y) ∨ a (D.varOf y),
      fun x hx => .inl ⟨x,hx,rfl⟩,good,?_,fail⟩
    intro x y h
    simp only [h]

private theorem onLeft (good : Good D) (a : V → Prop) :
    eval (left D mark) (fun v => ¬a v) ↔
      eval (raw D true) (fun v => ¬(forced D mark v ∨ a v)) := by
  constructor
  · intro e x hx
    obtain ⟨v,⟨_,hl,hp⟩,ha⟩ := e x (.inl hx)
    exact ⟨v,hl,fun h => h.elim hp ha⟩
  · intro e x hx
    obtain ⟨v,hl,ha⟩ := e x (hx.resolve_right (fun h => h good))
    exact ⟨v,⟨good,hl,fun p => ha (.inl p)⟩,fun h => ha (.inr h)⟩

private theorem onRight (good : Good D) (a : V → Prop) :
    eval (right D mark) a ↔ eval (raw D false) (fun v => forced D mark v ∨ a v) := by
  constructor
  · intro e x hx
    by_cases h : ∃ v, (raw D false).lit x v ∧ forced D mark v
    · obtain ⟨v,hv,hp⟩ := h
      exact ⟨v,hv,.inl hp⟩
    · obtain ⟨v,hv,ha⟩ := e x ⟨good,hx,h⟩
      exact ⟨v,hv,.inr ha⟩
  · intro e x hx
    obtain ⟨v,hv,ha⟩ := e x hx.2.1
    exact ⟨v,hv,ha.resolve_left (fun p => hx.2.2 ⟨v,hv,p⟩)⟩

private theorem bad [Nonempty X] (h : ¬Good D) :
    Dual (left D mark) (right D mark) := by
  intro a
  constructor
  · intro _ x hx
    exact False.elim (h hx.1)
  · intro _ e
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨v,hv,_⟩ := e x (.inr h)
    exact h hv.1

private theorem corrected [Nonempty X] (D : Diagram X C V) (mark : X → Prop) :
    Gamma D mark ↔ ¬Dual (left D mark) (right D mark) := by
  by_cases h : Good D
  · rw [witness h, Dual, Classical.not_forall]
    simp only [onLeft h, onRight h]
  · constructor
    · rintro ⟨_,_,good,_⟩
      exact False.elim (h good)
    · exact fun f => False.elim (f (bad h))

private theorem emptyMarks (good : Good D) :
    Gamma D (fun _ => False) ↔ ¬Dual (raw D true) (raw D false) := by
  rw [witness good, Dual, Classical.not_forall]
  simp [forced]

private theorem allMarks [Nonempty X] (good : Good D) :
    ¬Gamma D (fun _ => True) := by
  rintro ⟨U,pin,_,_,fail⟩
  apply fail
  constructor
  · exact fun _ x _ => ⟨x,rfl,pin x trivial⟩
  · intro _
    obtain ⟨x⟩ := ‹Nonempty X›
    have yes : ∃ y, D.side y = true := by
      by_cases hx : D.side x = true
      · exact ⟨x,hx⟩
      obtain ⟨y,_,hy⟩ := good.2 x
      exact ⟨y,by cases e : D.side y <;> cases f : D.side x <;> simp_all⟩
    obtain ⟨y,hy⟩ := yes
    exact ⟨y,hy,fun z _ => pin z trivial⟩

private theorem noRows (b : Bool) (x : X) :
    ¬(dropRows (raw D b) (forced D (fun _ => True))).active x := by
  intro hx
  exact hx.2 ⟨D.varOf x,⟨x,rfl,rfl⟩,⟨x,trivial,rfl⟩⟩

end OccurrenceDual

open OccurrenceDual

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_08515_c2.main := by
  intro X C V _ D
  refine ⟨corrected D,fun h => emptyMarks h,fun h => ⟨allMarks h,?_⟩⟩
  intro dual
  exact (dual (fun _ => False)).mpr
    (fun x hx => False.elim (noRows false x hx))
    (fun x hx => False.elim (noRows true x hx))
