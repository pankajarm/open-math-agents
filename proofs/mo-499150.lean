import OMAStatements.S_mo_499150
import Mathlib

open OMA.S_mo_499150 in
theorem OMA.solution : type_of% @OMA.S_mo_499150.main := by
  refine ⟨?_, ?_⟩
  · intro P _ _ _ _
    classical
    exact ⟨Finset.univ.filter (fun m => orderedTable m),
      Finset.univ.filter (fun m => orderedTable m ∧ hasIdentity m), by simp, by simp⟩
  · intro P _ m
    constructor
    · rintro ⟨⟨hassoc, hinv, hcomm⟩, hnat⟩
      have idem : ∀ a, m a a = a := by
        intro a
        obtain ⟨b, hb1, hb2⟩ := hinv a
        have he : m (m a b) (m a b) = m a b := by
          rw [← hassoc, hb1]
        rcases le_total a (m a b) with h | h
        · obtain ⟨f, hf, hfa⟩ := (hnat a (m a b)).2 h
          have hc : m f (m a b) = m (m a b) f := hcomm _ _ hf he
          rw [← hfa]
          calc m (m f (m a b)) (m f (m a b))
              = m (m f (m a b)) (m (m a b) f) := by rw [hc]
            _ = m f (m (m (m a b) (m a b)) f) := by simp only [hassoc]
            _ = m f (m f (m a b)) := by rw [he, hc]
            _ = m f (m a b) := by rw [← hassoc, hf]
        · obtain ⟨f, hf, hfa⟩ := (hnat (m a b) a).2 h
          have h0 : m (m f a) a = a := by rw [hfa, hb1]
          have h1 : m f a = a := by
            calc m f a = m f (m (m f a) a) := by rw [h0]
              _ = m (m (m f f) a) a := by simp only [hassoc]
              _ = a := by rw [hf, hfa, hb1]
          rw [h1] at hfa
          have h2 : m a b = a := hfa.symm
          rw [h2] at he
          exact he
      have comm : ∀ a b, m a b = m b a := fun a b => hcomm a b (idem a) (idem b)
      have key : ∀ a b, a ≤ b → m a b = a := by
        intro a b hab
        obtain ⟨f, hf, hfb⟩ := (hnat a b).2 hab
        rw [← hfb, hassoc, idem]
      intro a b
      rcases le_total a b with h | h
      · rw [key a b h, min_eq_left h]
      · rw [comm, key b a h, min_eq_right h]
    · intro h
      have hm : m = fun a b => min a b := funext fun a => funext fun b => h a b
      subst hm
      refine ⟨⟨fun a b c => min_assoc a b c, fun a => ⟨a, by simp⟩,
        fun a b _ _ => min_comm a b⟩, fun a b => ?_⟩
      constructor
      · rintro ⟨e, -, rfl⟩
        exact min_le_right e b
      · intro hab
        exact ⟨a, min_self a, min_eq_left hab⟩

