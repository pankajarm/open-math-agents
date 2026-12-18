import OMAStatements.S_mo_456726
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_456726.main := by
  intro A X add van jet N r t u hcan hr0 hr5 hr1 hry ht hu hvan hjet Y
  refine ⟨?_, ?_⟩
  · intro x x' y y' hx hx' hy hy' he
    by_cases hyy : y = y'
    · subst hyy
      exact ⟨hcan x x' y he, rfl⟩
    · exfalso
      have h1 := hry x x' y y' he
      have h2 := hr5 y [x, x']
      have h3 := hr1 x [x'] hx
      have h4 := hr1 x' [] hx'
      have h5 := ht [y', y, x, x']
      have h6 := hu [y', y, x, x']
      have hv : ∀ i, u [y', y, x, x'] i + 2 ≤ N := fun i =>
        hvan [y', y, x, x'] i y y' (by simp) (by simp) hyy (hy i) (hy' i)
      have := hv 0; have := hv 1; have := hv 2; have := hv 3
      omega
  · intro x y hx hy hj
    have h2 := hr1 x [y] hx
    have h3 := hr5 y []
    have h5 := ht [x, y]
    have h6 := hu [x, y]
    have hv : ∀ i, u [x, y] i + 2 ≤ N := fun i =>
      hjet [x, y] i x y (by simp) (by simp) hx (hy i) (hj i)
    have := hv 0; have := hv 1; have := hv 2; have := hv 3
    omega
