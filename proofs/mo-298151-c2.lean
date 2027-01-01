import OMAStatements.S_mo_298151_c2
import Mathlib.Data.Finset.Card

open OMA.S_mo_298151_c2 Relation

namespace SlideReduction

variable {V S : Type} [Fintype V] (r : V) (T : S → V → V) (M : S → S → Prop)

private lemma toStar
    (lift : ∀ a q, Slide r (T a) q → ∃ b, M a b ∧ T b = q)
    (a : S) (ha : Tree r (T a)) :
    ∃ b, EqvGen M a b ∧ ∀ x, T b x = r := by
  classical
  let off := fun a : S => Finset.univ.filter (fun x => T a x ≠ r)
  have mem (a : S) (x : V) : x ∈ off a ↔ T a x ≠ r := by simp [off]
  suffices h : ∀ n : ℕ, ∀ a, Tree r (T a) → (off a).card = n →
      ∃ b, EqvGen M a b ∧ ∀ x, T b x = r from h _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs hn
    by_cases full : ∀ x, T s x = r
    · exact ⟨s, .refl _, full⟩
    have ho : (off s).Nonempty := by
      obtain ⟨x, hx⟩ := not_forall.mp full
      exact ⟨x, (mem s x).mpr hx⟩
    obtain ⟨d, down⟩ := hs.2
    obtain ⟨x, hx, small⟩ := (off s).exists_min_image d ho
    have hp := (mem s x).mp hx
    have xr : x ≠ r := by rintro rfl; exact hp hs.1
    have gp : T s (T s x) = r := by
      by_contra ne
      exact (down x xr).not_ge (small _ ((mem s _).mpr ne))
    let q : V → V := fun y => if y = x then r else T s y
    have qx : q x = r := by simp [q]
    have stay (y) (hy : y ≠ x) : q y = T s y := if_neg hy
    have tq : Tree r q := by
      refine ⟨(stay r xr.symm).trans hs.1, d, ?_⟩
      intro y hy
      by_cases e : y = x
      · subst y
        rw [qx, ← gp]
        exact (down _ hp).trans (down x xr)
      · rw [stay y e]
        exact down y hy
    obtain ⟨b, hsb, hb⟩ := lift s q ⟨hs, tq, x, xr, hp, qx.trans gp.symm, stay⟩
    have ht : Tree r (T b) := hb.symm ▸ tq
    have lower : (off b).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      constructor
      · intro y hy
        rw [mem, hb] at hy
        have e : y ≠ x := by rintro rfl; exact hy qx
        exact (mem _ _).mpr ((stay y e) ▸ hy)
      · intro h
        exact ((mem b x).mp (h hx)) (by rw [hb, qx])
    obtain ⟨c, hbc, fin⟩ := ih _ lower b ht rfl
    exact ⟨c, .trans _ _ _ (.rel _ _ hsb) hbc, fin⟩

end SlideReduction

theorem OMA.solution : type_of% @OMA.S_mo_298151_c2.main := by
  intro V _ r
  suffices h : ∀ (S : Type) (T : S → V → V) (M : S → S → Prop),
      (∀ a q, Slide r (T a) q → ∃ b, M a b ∧ T b = q) →
      (∀ a b, (∀ x, T a x = r) → (∀ x, T b x = r) → EqvGen M a b) →
      ∀ a b, Tree r (T a) → Tree r (T b) → EqvGen M a b by
    refine ⟨h (V → V) id (Slide r) (fun _ q hq => ⟨q,hq,rfl⟩) ?_, h⟩
    intro a b ha hb
    have e : a = b := funext fun x => (ha x).trans (hb x).symm
    subst b
    exact .refl _
  intro S T M lift star a b ha hb
  obtain ⟨u, au, hu⟩ := SlideReduction.toStar r T M lift a ha
  obtain ⟨v, bv, hv⟩ := SlideReduction.toStar r T M lift b hb
  exact .trans _ _ _ au (.trans _ _ _ (star u v hu hv) (.symm _ _ bv))
