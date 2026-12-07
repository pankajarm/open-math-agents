import OMAStatements.S_mo_253831
import Mathlib

namespace OMA.W213c

open scoped Matrix BigOperators

lemma part1 (V : Type) [Fintype V] (G : SimpleGraph (Bool ⊕ V)) [DecidableRel G.Adj]
    (h : ∀ i, G.Adj (.inl false) i ↔ i = .inl true) (x : Bool ⊕ V → ℚ) :
    G.adjMatrix ℚ *ᵥ x = 0 ↔
      x (.inl true) = 0 ∧
      x (.inl false) = -(∑ j, G.adjMatrix ℚ (.inl true) (.inr j) * x (.inr j)) ∧
      ∀ i : V, ∑ j, G.adjMatrix ℚ (.inr i) (.inr j) * x (.inr j) = 0 := by
  classical
  have e1 : ∀ v, G.adjMatrix ℚ (.inl false) v = if v = .inl true then 1 else 0 := by
    intro v; simp [SimpleGraph.adjMatrix_apply, h]
  have e2 : ∀ v, G.adjMatrix ℚ v (.inl false) = if v = .inl true then 1 else 0 := by
    intro v; rw [SimpleGraph.adjMatrix_apply]; simp only [G.adj_comm v (Sum.inl false), h]
  have e3 : G.adjMatrix ℚ (.inl true) (.inl true) = 0 := by simp
  have row : ∀ v, (G.adjMatrix ℚ *ᵥ x) v = G.adjMatrix ℚ v (.inl true) * x (.inl true) +
      G.adjMatrix ℚ v (.inl false) * x (.inl false) +
      ∑ j, G.adjMatrix ℚ v (.inr j) * x (.inr j) := by
    intro v
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool]
  rw [funext_iff]
  constructor
  · intro H
    have H0 := H (.inl false)
    have H1 := H (.inl true)
    rw [row, e1, e1] at H0
    rw [row, e3, e2] at H1
    simp only [Pi.zero_apply] at H0 H1
    have hj : ∀ j : V, G.adjMatrix ℚ (Sum.inl false) (Sum.inr j) = 0 := by
      intro j; rw [e1]; simp
    simp only [hj, zero_mul, Finset.sum_const_zero, if_true, if_neg (show (Sum.inl false : Bool ⊕ V) ≠ Sum.inl true by simp)] at H0
    have hx : x (.inl true) = 0 := by linarith
    refine ⟨hx, ?_, ?_⟩
    · rw [hx, if_pos trivial] at H1; linarith
    · intro i
      have Hi := H (.inr i)
      rw [row, e2] at Hi
      rw [hx, if_neg (by simp)] at Hi
      simpa using Hi
  · rintro ⟨hx, hf, hi⟩ v
    rw [row, hx, mul_zero, zero_add, Pi.zero_apply]
    rcases v with b | i
    · cases b
      · rw [e2]; simp only [if_neg (show (Sum.inl false : Bool ⊕ V) ≠ Sum.inl true by simp)]
        have hj : ∀ j : V, G.adjMatrix ℚ (Sum.inl false) (Sum.inr j) = 0 := by
          intro j; rw [e1]; simp
        simp only [hj, zero_mul, Finset.sum_const_zero, add_zero]
      · rw [e2, if_pos rfl, hf]; ring
    · rw [e2, if_neg (by simp), hi]; ring

end OMA.W213c

open scoped Matrix in
open OMA.W213c in
theorem OMA.solution : type_of% @OMA.S_mo_253831.main := by
  refine ⟨fun V _ G _ h x => part1 V G h x, ?_⟩
  intro n
  refine ⟨SimpleGraph.isTree_starGraph _, ?_⟩
  set G := SimpleGraph.starGraph (Sum.inl true : Bool ⊕ Fin n) with hG
  have h : ∀ i, G.Adj (.inl false) i ↔ i = .inl true := by
    intro i; rw [hG, SimpleGraph.starGraph_adj]; aesop
  have a1 : ∀ j : Fin n, G.adjMatrix ℚ (.inl true) (.inr j) = 1 := by
    intro j; simp [hG, SimpleGraph.adjMatrix_apply]
  have a2 : ∀ i j : Fin n, G.adjMatrix ℚ (.inr i) (.inr j) = 0 := by
    intro i j; simp [hG, SimpleGraph.adjMatrix_apply]
  have mem : ∀ x : Bool ⊕ Fin n → ℚ, x ∈ (G.adjMatrix ℚ).mulVecLin.ker ↔
      x (.inl true) = 0 ∧ x (.inl false) = -(∑ j, x (.inr j)) := by
    intro x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, part1 (Fin n) G h x]
    simp only [a1, a2, one_mul, zero_mul, Finset.sum_const_zero, implies_true, and_true]
  let e : (G.adjMatrix ℚ).mulVecLin.ker ≃ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x j => x.1 (.inr j)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      invFun := fun y => ⟨Sum.elim (fun b => if b then 0 else -(∑ j, y j)) y, by
        rw [mem]; simp⟩
      left_inv := by
        intro x
        obtain ⟨h1, h2⟩ := (mem x.1).1 x.2
        apply Subtype.ext
        funext v
        rcases v with b | i
        · cases b
          · simp [h2]
          · simp [h1]
        · rfl
      right_inv := fun y => rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

