import OMAStatements.S_mo_500566_c2
import Mathlib.Init

open OMA.S_mo_500566_c2

theorem OMA.solution : type_of% @OMA.S_mo_500566_c2.main := by
  have charac (Q : Nat → Nat → Prop) :
      certificate Q ↔ ∀ i, Q i (i+1) ∨ Q (i+1) i := by
    constructor
    · intro h i
      apply Classical.byContradiction
      intro hn
      let f := fun j : Nat => if j = i then i+1 else if j = i+1 then i else j
      have inj : Function.Injective f := by
        intro a b e
        dsimp [f] at e
        split at e <;> split at e <;> try omega
        all_goals split at e <;> try omega
        all_goals split at e <;> omega
      have ok : ∀ a b, Q a b → (f a < f b ↔ a < b) := by
        intro a b hab
        have h₁ : ¬(a=i ∧ b=i+1) := by
          rintro ⟨rfl,rfl⟩
          exact hn (Or.inl hab)
        have h₂ : ¬(b=i ∧ a=i+1) := by
          rintro ⟨rfl,rfl⟩
          exact hn (Or.inr hab)
        dsimp [f]
        split <;> split <;> try omega
        all_goals split <;> try omega
        all_goals split <;> omega
      have bad := h f inj ok i (i+1) (by omega)
      simp [f] at bad
      omega
    · intro adj f inj hf
      have step (i : Nat) : f i < f (i+1) := by
        rcases adj i with h|h
        · exact (hf i (i+1) h).mpr (by omega)
        · have rev := hf (i+1) i h
          have ne : f i ≠ f (i+1) := fun eq => Nat.ne_of_lt (Nat.lt_succ_self i) (inj eq)
          omega
      intro i j hj
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases he : i = j
        · rw [he]
          exact step j
        exact Nat.lt_trans (ih (by omega)) (step j)
  refine ⟨charac, ?_⟩
  intro L h
  have bound (S : List (Nat × Nat)) :
      ∃ b, ∀ p ∈ S, p.1 < b := by
    induction S with
    | nil => exact ⟨0, by simp⟩
    | cons a S ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨b+a.1+1,?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hs
      · omega
      · have := hb p hs
        omega
  obtain ⟨b,hb⟩ := bound L
  rcases (charac _).mp h b with h₁|h₂
  · exact Nat.lt_irrefl _ (hb _ h₁)
  · exact Nat.not_lt_of_le (Nat.le_succ b) (hb _ h₂)
