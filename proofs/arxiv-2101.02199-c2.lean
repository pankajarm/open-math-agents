import OMAStatements.S_arxiv_2101_02199_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2101_02199_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_02199_c2.main := by
  intro X I _ _ s t o u L C z hu hz hc poin minimize
  let y := fun x => ⌊L*u x⌋
  have yo : y o = 0 := by simp [y, hu]
  have approx (x : X) : -1 ≤ error u L y x ∧ error u L y x ≤ 0 := by
    unfold error y
    constructor <;> linarith [Int.floor_le (L*u x), Int.lt_floor_add_one (L*u x)]
  have edge (i : I) : (error u L y (s i) - error u L y (t i))^2 ≤ 1 := by
    let a := error u L y (s i) - error u L y (t i)
    have h : -1 ≤ a ∧ a ≤ 1 := by
      unfold a
      constructor <;> linarith [(approx (s i)).1, (approx (s i)).2,
        (approx (t i)).1, (approx (t i)).2]
    change a^2 ≤ 1
    nlinarith [mul_nonneg (show 0 ≤ 1-a by linarith [h.2])
      (show 0 ≤ 1+a by linarith [h.1])]
  have G : grad s t (error u L y) ≤ Fintype.card I := by
    simpa [grad] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => edge i)
  have h := (poin (error u L z) (by simp [error, hz, hu])).trans
    (mul_le_mul_of_nonneg_left ((minimize y yo).trans G) hc)
  refine ⟨h, ?_⟩
  intro large
  have point (v : X) : L^2 * (u v)^2 ≤ 2 * (z v : ℝ)^2 + 2 * (error u L z v)^2 := by
    unfold error
    nlinarith [sq_nonneg (2*(z v : ℝ)-L*u v)]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ => point v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at total
  linarith
