import OMAStatements.S_mo_32182
import Mathlib
-- Credit: @pankajarm

theorem OMA.mo32182_aux {A C : Type} (δ : A → Set (C × A)) (Q : C → C → Prop)
    (R : A → A → Prop) :
    ((∀ ⦃x y⦄, R x y → ∀ ⦃a x'⦄, (a, x') ∈ δ x →
        ∃ b y', (b, y') ∈ δ y ∧ Q a b ∧ R x' y') ↔
      ∃ γ : {p : A × A // R p.1 p.2} →
          Set ({l : C × C // Q l.1 l.2} × {p : A × A // R p.1 p.2}),
        (∀ p, (fun t => (t.1.val.1, t.2.val.1)) '' γ p = δ p.val.1) ∧
        (∀ p, (fun t => (t.1.val.2, t.2.val.2)) '' γ p ⊆ δ p.val.2)) := by
  constructor
  · intro h
    refine ⟨fun p => {t | (t.1.val.1, t.2.val.1) ∈ δ p.val.1 ∧
        (t.1.val.2, t.2.val.2) ∈ δ p.val.2}, ?_, ?_⟩
    · intro p
      ext ⟨a, x'⟩
      constructor
      · rintro ⟨t, ht, he⟩
        rw [← he]
        exact ht.1
      · intro hax
        obtain ⟨b, y', hb, hq, hr⟩ := h p.2 hax
        exact ⟨(⟨(a, b), hq⟩, ⟨(x', y'), hr⟩), ⟨hax, hb⟩, rfl⟩
    · intro p
      rintro _ ⟨t, ht, rfl⟩
      exact ht.2
  · rintro ⟨γ, h1, h2⟩ x y hxy a x' hax
    rw [← h1 ⟨(x, y), hxy⟩] at hax
    obtain ⟨t, ht, he⟩ := hax
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨t.1.val.2, t.2.val.2, h2 ⟨(x, y), hxy⟩ ⟨t, ht, rfl⟩, t.1.2, t.2.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_32182.main :=
  fun δ Q R _ => OMA.mo32182_aux δ Q R
