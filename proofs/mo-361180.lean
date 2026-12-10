import OMAStatements.S_mo_361180
import Mathlib

namespace OMA.W255_361180
open OMA.S_mo_361180

theorem rp_inj {m : ℕ} (a b : Bool ⊕ Fin m)
    (h : ∀ x : Fin m → Bool, readPointer x a = readPointer x b) : a = b := by
  rcases a with a | i <;> rcases b with b | l
  · have := h (fun _ => false); simp [readPointer] at this; rw [this]
  · have := h (fun _ => !a); simp [readPointer] at this
  · have := h (fun _ => !b); simp [readPointer] at this
  · by_contra hne
    have hil : i ≠ l := fun e => hne (by rw [e])
    have := h (fun t => decide (t = i)); simp [readPointer] at this; exact hil this.symm

theorem forward {m n : ℕ} (f : (Fin m → Bool) → (Fin n → Bool))
    (hf : ordinaryCubeMorphism f) :
    ∃! p : Bool ⊕ Fin n → Bool ⊕ Fin m, orderedPointer p ∧ evaluate p = f := by
  classical
  let p : Bool ⊕ Fin n → Bool ⊕ Fin m := fun s =>
    match s with
    | .inl b => .inl b
    | .inr j => if h : ∃ i, ∀ x, f x j = x i then .inr h.choose else .inl (f (fun _ => false) j)
  have hp : ∀ j x, readPointer x (p (.inr j)) = f x j := by
    intro j x
    by_cases h : ∃ i, ∀ x, f x j = x i
    · simp only [p, dif_pos h, readPointer]; exact (h.choose_spec x).symm
    · simp only [p, dif_neg h, readPointer]
      rcases hf.1 j with ⟨b, hb⟩ | h'
      · rw [hb, hb]
      · exact absurd h' h
  have hpe : evaluate p = f := by
    funext x j; exact hp j x
  refine ⟨p, ⟨⟨fun b => rfl, ?_⟩, hpe⟩, ?_⟩
  · intro j k x y hjk hx hy
    apply hf.2 j k x y hjk
    · intro z; rw [← hp j z, hx]; rfl
    · intro z; rw [← hp k z, hy]; rfl
  · rintro q ⟨hq1, hq2⟩
    funext s
    rcases s with b | j
    · rw [hq1.1 b]
    · apply rp_inj
      intro x
      rw [hp j x, ← hq2]; rfl

theorem backward {m n : ℕ} (f : (Fin m → Bool) → (Fin n → Bool))
    (h : ∃! p : Bool ⊕ Fin n → Bool ⊕ Fin m, orderedPointer p ∧ evaluate p = f) :
    ordinaryCubeMorphism f := by
  obtain ⟨p, ⟨hp1, hp2⟩, -⟩ := h
  subst hp2
  refine ⟨fun j => ?_, ?_⟩
  · rcases hpj : p (.inr j) with b | i
    · left; exact ⟨b, fun x => by simp [evaluate, hpj, readPointer]⟩
    · right; exact ⟨i, fun x => by simp [evaluate, hpj, readPointer]⟩
  · intro j k i l hjk hi hl
    have ei : p (.inr j) = .inr i := rp_inj _ _ (fun x => by
      have := hi x; simp only [evaluate] at this; rw [this]; rfl)
    have el : p (.inr k) = .inr l := rp_inj _ _ (fun x => by
      have := hl x; simp only [evaluate] at this; rw [this]; rfl)
    exact hp1.2 j k i l hjk ei el

end OMA.W255_361180

open OMA.S_mo_361180 in
theorem OMA.solution : type_of% @OMA.S_mo_361180.main := by
  refine ⟨fun m n f => ⟨OMA.W255_361180.forward f, OMA.W255_361180.backward f⟩, ?_, ?_⟩
  · intro m n k p q hp hq
    refine ⟨⟨fun b => by simp [hp.1, hq.1], ?_⟩, ?_⟩
    · intro j l x y hjl hx hy
      simp only [Function.comp] at hx hy
      rcases hqj : q (.inr j) with b | j'
      · rw [hqj, hp.1] at hx; cases hx
      rcases hql : q (.inr l) with b | l'
      · rw [hql, hp.1] at hy; cases hy
      rw [hqj] at hx; rw [hql] at hy
      exact hp.2 j' l' x y (hq.2 j l j' l' hjl hqj hql) hx hy
    · funext x j
      simp only [evaluate, Function.comp]
      rcases hqj : q (.inr j) with b | j'
      · simp [hp.1, readPointer]
      · simp [readPointer, evaluate]
  · intro n
    refine ⟨⟨fun b => rfl, fun j k x y hjk hx hy => ?_⟩, ?_⟩
    · simp only [id] at hx hy; cases hx; cases hy; exact hjk
    · funext x j; rfl
