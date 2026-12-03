import OMAStatements.S_arxiv_1905_07554
import Mathlib
theorem OMA.W237.aux1905.{u} : ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (G : ℕ → Submodule ℝ L) [DirectSum.Decomposition G],
    (∀ m n : ℕ, (0 < m ∨ 0 < n) →
      ∀ x ∈ G m, ∀ y ∈ G n, ⁅x, y⁆ ∈ G (m + n - 1)) →
    (∀ x ∈ G 0, ∀ y ∈ G 0, ⁅x, y⁆ = 0) →
    ∀ (n : ℕ) (xs : List L), xs.length = n + 1 →
    (∀ x ∈ xs, x ∈ G 0) → ∀ y : L, y ∈ G n →
    xs.foldr (fun x z => ⁅x, z⁆) y = 0 := by
  intro L _ _ G _ hG h0 n xs hlen hxs y hy
  have key : ∀ (ys : List L), (∀ x ∈ ys, x ∈ G 0) → ys.length ≤ n →
      ys.foldr (fun x z => ⁅x, z⁆) y ∈ G (n - ys.length) := by
    intro ys
    induction ys with
    | nil => intro _ _; simpa using hy
    | cons a t ih =>
      intro hall hl
      simp only [List.length_cons] at hl ⊢
      have ht := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (by omega)
      have ha := hall a (List.mem_cons_self)
      have := hG 0 (n - t.length) (Or.inr (by omega)) a ha _ ht
      simp only [List.foldr_cons]
      convert this using 2
      omega
  cases xs with
  | nil => simp at hlen
  | cons a t =>
    simp only [List.length_cons] at hlen
    have ht := key t (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) (by omega)
    rw [show n - t.length = 0 by omega] at ht
    simp only [List.foldr_cons]
    exact h0 a (hxs a List.mem_cons_self) _ ht
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := OMA.W237.aux1905
