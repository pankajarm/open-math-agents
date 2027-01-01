import OMAStatements.S_arxiv_1806_11180_c2
import Mathlib.Init

open OMA.S_arxiv_1806_11180_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_11180_c2.main := by
  intro I X P le G r N step ref trans directed wf ground generic
  have mono : ∀ i u p q, le q p → forces le r N i u p → forces le r N i u q := by
    intro i u
    induction u with
    | atom A => exact fun p q h a s k => a s (trans s q p k h)
    | prior j x => exact fun p q h a => ⟨a.1, fun s k => a.2 s (trans s q p k h)⟩
    | neg u => exact fun p q h a s k => a s (trans s q p k h)
    | both u v a b => exact fun p q h m => ⟨a p q h m.1, b p q h m.2⟩
    | ex f a =>
      intro p q h m
      obtain ⟨x,hx⟩ := m
      exact ⟨x, a x p q h hx⟩
  have truth : ∀ i Y, (∀ j, r j i → ∀ x, Y j x ↔ ∃ p, G p ∧ N j x p) →
      ∀ u, ready le G r N i u →
      (holds le G r i Y u ↔ ∃ p, G p ∧ forces le r N i u p) := by
    intro i Y past u
    induction u with
    | atom A => intro; rfl
    | prior j x =>
      intro _
      constructor
      · intro h
        obtain ⟨p,g,a⟩ := (past j h.1 x).mp h.2
        refine ⟨p,g,h.1,?_⟩
        intro q k
        exact (ground j x q).mpr (mono j _ p q k ((ground j x p).mp a))
      · rintro ⟨p,g,a⟩
        exact ⟨a.1, (past j a.1 x).mpr ⟨p,g,a.2 p (ref p)⟩⟩
    | neg u ih =>
      rintro ⟨h,p,g,a⟩
      constructor
      · intro v
        exact a.elim (fun k => False.elim (v ((ih h).mpr ⟨p,g,k⟩))) (fun k => ⟨p,g,k⟩)
      · rintro ⟨q,b,m⟩ v
        obtain ⟨s,c,n⟩ := (ih h).mp v
        obtain ⟨t,_,l,k⟩ := directed q s b c
        exact m t l (mono i _ s t k n)
    | both u v a b =>
      rintro ⟨h,k⟩
      constructor
      · intro y
        obtain ⟨p,g,m⟩ := (a h).mp y.1
        obtain ⟨q,f,n⟩ := (b k).mp y.2
        obtain ⟨s,c,j,l⟩ := directed p q g f
        exact ⟨s,c,mono i _ p s j m,mono i _ q s l n⟩
      · rintro ⟨p,g,m⟩
        exact ⟨(a h).mpr ⟨p,g,m.1⟩,(b k).mpr ⟨p,g,m.2⟩⟩
    | ex f a =>
      intro h
      constructor
      · rintro ⟨x,y⟩
        obtain ⟨p,g,m⟩ := (a x (h x)).mp y
        exact ⟨p,g,x,m⟩
      · rintro ⟨p,g,x,m⟩
        exact ⟨x,(a x (h x)).mpr ⟨p,g,m⟩⟩
  constructor
  · intro i u p
    by_cases a : ∃ q, le q p ∧ forces le r N i u q
    · obtain ⟨q,k,m⟩ := a
      exact ⟨q,k,Or.inl m⟩
    · exact ⟨p,ref p,Or.inr (fun q k m => a ⟨q,k,m⟩)⟩
  intro Y
  have lemmaStep : ∀ i, (∀ j, r j i → ∀ x, Y j x ↔ ∃ p, G p ∧ N j x p) →
      ∀ x, holds le G r i Y (step i x) ↔ ∃ p, G p ∧ N i x p := by
    intro i ih x
    rw [truth i Y ih _ (generic i x)]
    exact exists_congr (fun p => and_congr_right fun _ => (ground i x p).symm)
  constructor
  · intro sol
    have a : ∀ i x, Y i x ↔ ∃ p, G p ∧ N i x p :=
      fun i => wf.induction i (C := fun j => ∀ x, Y j x ↔ ∃ p, G p ∧ N j x p)
        (fun j ih x => (sol j x).trans (lemmaStep j ih x))
    exact funext (fun i => funext (fun x => propext (a i x)))
  · intro a i x
    have h : ∀ j z, Y j z ↔ ∃ p, G p ∧ N j z p := by rw [a]; intros; rfl
    exact (h i x).trans (lemmaStep i (fun j _ => h j) x).symm
