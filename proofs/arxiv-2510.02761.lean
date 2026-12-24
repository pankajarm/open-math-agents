import OMAStatements.S_arxiv_2510_02761
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_02761.main := by
  intro T u v ut vt ux vx hcu hcv hut hvt hux hvx h1 h2 h0
  have hcons : ∀ x, ∀ t ∈ Ico 0 T, u x t ^ 2 + v x t ^ 2 = 1 := by
    intro x t ht
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hc : ContinuousOn (fun s => u x s ^ 2 + v x s ^ 2) (Icc 0 t) :=
      (((hcu x).mono hsub).pow 2).add (((hcv x).mono hsub).pow 2)
    have hd : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun s => u x s ^ 2 + v x s ^ 2) 0 (Ici s) s := by
      intro s hs
      have hs' : s ∈ Ico 0 T := ⟨hs.1, lt_trans hs.2 ht.2⟩
      have hh := ((hut x s hs').pow 2).add ((hvt x s hs').pow 2)
      have e1 : ut x s = v x s * vx x s := by linarith [h1 x s hs']
      have e2 : vt x s = -(u x s * vx x s) := by linarith [h2 x s hs']
      have key : ((2 : ℕ) : ℝ) * u x s ^ (2 - 1) * ut x s + ((2 : ℕ) : ℝ) * v x s ^ (2 - 1) * vt x s
          = 0 := by
        rw [e1, e2]
        push_cast
        ring
      rw [key] at hh
      exact hh
    have := constant_of_has_deriv_right_zero hc hd t ⟨ht.1, le_rfl⟩
    rw [this, (h0 x).1, (h0 x).2]
    linarith [Real.cos_sq_add_sin_sq x]
  intro x t ht
  refine ⟨hcons x t ht, ?_⟩
  have hd1 : HasDerivAt (fun y => u y t ^ 2 + v y t ^ 2)
      ((2 : ℕ) * u x t ^ (2 - 1) * ux x t + (2 : ℕ) * v x t ^ (2 - 1) * vx x t) x :=
    ((hux x t ht).pow 2).add ((hvx x t ht).pow 2)
  have hd2 : HasDerivAt (fun y => u y t ^ 2 + v y t ^ 2) 0 x := by
    have : (fun y => u y t ^ 2 + v y t ^ 2) = fun _ => (1 : ℝ) := by
      funext y
      exact hcons y t ht
    rw [this]
    exact hasDerivAt_const x 1
  have hz := hd1.unique hd2
  push_cast at hz
  have e1 : ut x t = v x t * vx x t := by linarith [h1 x t ht]
  rw [e1]
  nlinarith [hz]
