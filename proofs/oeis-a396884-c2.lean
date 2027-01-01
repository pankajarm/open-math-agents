import OMAStatements.S_oeis_a396884_c2
import Mathlib.Init

open OMA.S_oeis_a396884_c2

private theorem moveInj {f : Cell → Cell} (hf : Move f) :
    ∀ p q, f p = f q → p = q := by
  induction hf with
  | shift a b c h =>
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩ he
    simp only [Prod.mk.injEq] at he ⊢
    omega
  | swapY =>
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩ he
    simp only [Prod.mk.injEq] at he ⊢
    grind
  | swapZ =>
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩ he
    simp only [Prod.mk.injEq] at he ⊢
    grind
  | comp _ _ ihf ihg =>
    intro p q he
    exact ihg p q (ihf _ _ he)

theorem OMA.solution : type_of% @OMA.S_oeis_a396884_c2.main := by
  have hpair : dimer base tip := by unfold dimer base tip; decide
  have hne : base ≠ tip := by decide
  refine ⟨hpair, ?_, ?_, ?_⟩
  · rintro ⟨x,y,z⟩ q ⟨h,hq⟩
    have hs := Move.shift (-x) (-y) (-z) (by change x+y+z = 0 at h; omega)
    rcases hq with rfl | rfl | rfl
    · refine ⟨_,hs,?_,?_⟩ <;> simp [base,tip] <;> omega
    · refine ⟨_,Move.comp Move.swapY hs,?_,?_⟩ <;> simp [base,tip] <;> omega
    · refine ⟨_,Move.comp Move.swapZ hs,?_,?_⟩ <;> simp [base,tip] <;> omega
  · intro R C hinj h
    obtain ⟨f,hf,hp,hq⟩ := h base tip hpair
    have hdiff : f base ≠ f tip := fun e => hne (hinj f hf _ _ e)
    match C with
    | [] => simp at hp
    | [_] => simp at hp hq; grind
    | _ :: _ :: _ => simp
  · intro C h hl
    obtain ⟨f,hf,hp,hq⟩ := h base tip hpair
    have hdiff : f base ≠ f tip := fun e => hne (moveInj hf _ _ e)
    refine ⟨f,hf,?_⟩
    match C with
    | [] | [_] | _ :: _ :: _ :: _ => simp at hl
    | [u,v] =>
      intro p
      simp at hp hq ⊢
      grind
