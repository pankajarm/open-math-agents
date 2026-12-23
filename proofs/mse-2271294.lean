import OMAStatements.S_mse_2271294
import Mathlib
-- Credit: @pankajarm

open OMA.S_mse_2271294 in
theorem OMA.mse2271294_snoc {V : Type} (D : V → V → ℝ) (f y : V) :
    ∀ (ys : List V) (x : V), cost D f x (ys ++ [y]) = cost D y x ys + D y f := by
  intro ys
  induction ys with
  | nil => intro x; simp [cost]
  | cons z zs ih => intro x; simp only [List.cons_append, cost, ih]; ring

open OMA.S_mse_2271294 in
theorem OMA.mse2271294_rev {V : Type} (D : V → V → ℝ) (hs : ∀ a b, D a b = D b a) (f : V) :
    ∀ (ys : List V) (x : V), cost D f x ys = cost D x f ys.reverse := by
  intro ys
  induction ys generalizing f with
  | nil => intro x; simp [cost, hs]
  | cons z zs ih =>
    intro x
    rw [List.reverse_cons, OMA.mse2271294_snoc, cost, ih, hs z x]
    ring

open OMA.S_mse_2271294 in
theorem OMA.mse2271294_before {V : Type} (u v : V) (hne : u ≠ v) (xs : List V)
    (hu : u ∈ xs) (hv : v ∈ xs) : before u v xs ∨ before u v xs.reverse := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hu
  by_cases hvt : v ∈ t
  · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem hvt
    exact Or.inl ⟨s, t1, t2, rfl⟩
  · have hvs : v ∈ s := by
      rcases List.mem_append.mp hv with h | h
      · exact h
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hne
        · exact absurd h hvt
    obtain ⟨s1, s2, rfl⟩ := List.append_of_mem hvs
    right
    refine ⟨t.reverse, s2.reverse, s1.reverse, ?_⟩
    simp

theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  rcases OMA.mse2271294_before u v hne xs hu hv with h | h
  · exact ⟨xs, List.Perm.refl _, h, rfl⟩
  · exact ⟨xs.reverse, List.reverse_perm xs, h, (OMA.mse2271294_rev D hs depot xs depot).symm⟩
