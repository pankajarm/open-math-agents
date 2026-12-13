import OMAStatements.S_mo_443214
import Mathlib

-- Credit: @pankajarm

theorem OMA.x202w5_neg {A : Type} [Ring A] (ν : A → NNReal)
    (h1 : ν 1 = 1) (hm : ∀ a b : A, ν (a * b) = ν a * ν b) (a : A) : ν (-a) = ν a := by
  have h : ν (-1) * ν (-1) = 1 := by rw [← hm]; simp [h1]
  have hn : ν (-1) = 1 := by
    rcases lt_trichotomy (ν (-1)) 1 with h' | h' | h'
    · have : ν (-1) * ν (-1) < 1 := by
        calc ν (-1) * ν (-1) ≤ ν (-1) * 1 := by gcongr
          _ < 1 := by simpa using h'
      exact absurd h this.ne
    · exact h'
    · have : 1 < ν (-1) * ν (-1) := by
        calc (1:NNReal) < ν (-1) := h'
          _ = ν (-1) * 1 := by simp
          _ ≤ ν (-1) * ν (-1) := by gcongr
      exact absurd h this.ne'
  rw [show -a = -1 * a by simp, hm, hn, one_mul]

theorem OMA.x202w5_lt {A : Type} [Ring A] (ν : A → NNReal)
    (h1 : ν 1 = 1) (hm : ∀ a b : A, ν (a * b) = ν a * ν b)
    (hu : ∀ a b : A, ν (a + b) ≤ max (ν a) (ν b)) (a b : A) (hab : ν a < ν b) :
    ν (a + b) = max (ν a) (ν b) := by
  have e : ν b ≤ max (ν (a + b)) (ν a) := by
    have := hu (a + b) (-a)
    rwa [OMA.x202w5_neg ν h1 hm, show a + b + -a = b by abel] at this
  have h2 := hu a b
  rw [max_eq_right hab.le] at h2 ⊢
  rcases le_total (ν (a + b)) (ν a) with h | h
  · rw [max_eq_right h] at e; exact absurd e (not_le.mpr hab)
  · rw [max_eq_left h] at e; exact le_antisymm h2 e

theorem OMA.solution : type_of% @OMA.S_mo_443214.main := by
  intro A _ ν _ h1 hm hu
  refine ⟨fun a b => (hu a b).trans (max_le le_self_add le_add_self),
    OMA.x202w5_neg ν h1 hm, fun a b hab => ?_⟩
  rcases lt_or_gt_of_ne hab with h | h
  · exact OMA.x202w5_lt ν h1 hm hu a b h
  · rw [add_comm, max_comm]; exact OMA.x202w5_lt ν h1 hm hu b a h
