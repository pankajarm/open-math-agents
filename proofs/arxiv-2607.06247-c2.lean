import OMAStatements.S_arxiv_2607_06247_c2
import Mathlib

namespace WH03cat
open OMA.S_arxiv_2607_06247_c2

lemma app_nil (t : Cat) : app t .e = t := by
  induction t with
  | e => rfl
  | cons a b _ ihb => simp [app, ihb]

lemma app_assoc (s t v : Cat) : app (app s t) v = app s (app t v) := by
  induction s with
  | e => rfl
  | cons a b _ ihb => simp [app, ihb]

lemma numNodes_app (s t : Cat) : (app s t).size = s.size + t.size := by
  induction s with
  | e => simp [app, Cat.size]
  | cons a b _ ihb => simp [app, Cat.size, ihb]; omega

lemma numNodes_om (s t : Cat) : (om s t).size = s.size + t.size := by
  induction s with
  | e => simp [om, Cat.size]
  | cons a b iha ihb =>
    cases b with
    | e => simp [om, Cat.size, iha]; omega
    | cons c d => simp only [om, Cat.size] at ihb ⊢; rw [ihb]; omega

/-- Lemma 2.3: `(t ⊕ λ u) ⊖ v = t ⊕ λ (u ⊖ v)`. -/
lemma om_app_lam (t u v : Cat) : om (app t (lam u)) v = app t (lam (om u v)) := by
  induction t with
  | e => simp [app, lam, om]
  | cons a b _ ihb =>
    cases b with
    | e => simp [app, lam, om]
    | cons c d => simp only [app] at ihb ⊢; rw [om, ← ihb]

/-- Lemma 2.7 (last-return form). -/
lemma h_app_lam (u v : Cat) : h (app u (lam v)) = app (h v) (lam (h u)) := by
  induction u with
  | e => simp [app, lam, h, om, gam]
  | cons a b _ ihb =>
    simp only [app, h]
    rw [ihb, om_app_lam]

lemma last_return (t : Cat) (ht : t ≠ .e) :
    ∃ u v, t = app u (lam v) := by
  induction t with
  | e => exact absurd rfl ht
  | cons a b _ ihb =>
    by_cases hb : b = .e
    · subst hb; exact ⟨.e, a, rfl⟩
    · obtain ⟨u, v, rfl⟩ := ihb hb
      exact ⟨.cons a u, v, rfl⟩

lemma h_invol_aux (n : ℕ) : ∀ t : Cat, t.size ≤ n → h (h t) = t := by
  induction n with
  | zero =>
    intro t ht
    cases t with
    | e => rfl
    | cons _ _ => simp [Cat.size] at ht
  | succ n ih =>
    intro t ht
    by_cases h0 : t = .e
    · subst h0; rfl
    obtain ⟨u, v, rfl⟩ := last_return t h0
    have hs := numNodes_app u (lam v)
    simp only [lam, Cat.size] at hs
    rw [h_app_lam, h_app_lam, ih u (by unfold lam at ht; omega), ih v (by unfold lam at ht; omega)]

lemma h_invol (t : Cat) : h (h t) = t := h_invol_aux _ t le_rfl

lemma numNodes_h (t : Cat) : (h t).size = t.size := by
  induction t with
  | e => rfl
  | cons a b iha ihb =>
    simp only [h, numNodes_om, gam, numNodes_app, lam, Cat.size, iha, ihb]; omega

lemma app_lam_inj (u v u' v' : Cat) (hh : app u (lam v) = app u' (lam v')) :
    u = u' ∧ v = v' := by
  induction u generalizing u' with
  | e =>
    cases u' with
    | e => simp [app, lam] at hh; exact ⟨rfl, hh⟩
    | cons c d =>
      simp only [app, lam, Cat.cons.injEq] at hh
      have := congrArg Cat.size hh.2
      rw [numNodes_app] at this; simp [Cat.size] at this
  | cons a b _ ihb =>
    cases u' with
    | e =>
      simp only [app, lam, Cat.cons.injEq] at hh
      have := congrArg Cat.size hh.2
      rw [numNodes_app] at this; simp [Cat.size] at this
    | cons c d =>
      simp only [app, Cat.cons.injEq] at hh
      obtain ⟨h1, h2⟩ := ihb d hh.2
      exact ⟨by rw [hh.1, h1], h2⟩

lemma fixed_iff (t : Cat) : h t = t ↔ t = .e ∨ ∃ u, t = app u (lam (h u)) := by
  constructor
  · intro hf
    by_cases h0 : t = .e
    · exact Or.inl h0
    right
    obtain ⟨u, v, rfl⟩ := last_return t h0
    rw [h_app_lam] at hf
    obtain ⟨h1, _⟩ := app_lam_inj _ _ _ _ hf
    refine ⟨u, ?_⟩
    rw [← h1, h_invol]
  · rintro (rfl | ⟨u, rfl⟩)
    · rfl
    · rw [h_app_lam, h_invol]

end WH03cat

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06247_c2.main :=
  ⟨WH03cat.h_invol, WH03cat.numNodes_h, WH03cat.h_app_lam, WH03cat.fixed_iff, by decide⟩
