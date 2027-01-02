import OMAStatements.S_arxiv_2002_10323_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2002_10323_c2

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_10323_c2.main := by
  intro F H _ _ i j f g a b A B C t hf hg ht ha hb hv
  obtain ⟨p, M, hp, eq⟩ := hv
  let r := fun (u : H → ℝ) x => -δ u (i x) (j x)
  have pull (u : H → ℝ) (k : ℝ)
      (h : ∀ x y, δ u (j x) (j y) = k * δ u (i x) (i y)) (x y : F) :
      δ (u ∘ t) x y = (1+k)*δ u (i x) (i y) + δ (r u) x y := by
    have e := h x y
    dsimp [δ, r, t] at e ⊢
    rw [map_mul, map_mul]
    linarith
  let q := fun x y z => (1+a)*(1+b)*p (i x) (i y) (i z) +
      r f x * δ (g ∘ t) y z + (1+a)*δ f (i x) (i y)*r g z
  refine ⟨q, |(1+a)*(1+b)| * M + A*C + |1+a| * A*B, ?_, ?_⟩
  · intro x y z
    have aux {u v d e : ℝ} (h : |u| ≤ d) (k : |v| ≤ e) : |u*v| ≤ d*e := by
      rw [abs_mul]
      exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)
    have hbnd {u v : ℝ} : |u+v| ≤ |u|+|v| := abs_add_le _ _
    unfold q
    apply hbnd.trans
    apply add_le_add
    · apply hbnd.trans
      exact add_le_add (aux le_rfl (hp _ _ _))
        (aux (by simpa [r] using hf (i x) (j x)) (ht _ _))
    · exact aux (aux le_rfl (hf _ _)) (by simpa [r] using hg (i z) (j z))
  · intro x y z w
    have expand : boundary q x y z w =
        (1+a)*(1+b)*boundary p (i x) (i y) (i z) (i w) +
        δ (r f) x y * δ (g ∘ t) z w + (1+a)*δ f (i x) (i y)*δ (r g) z w := by
      simp only [boundary, q, δ, map_mul, mul_assoc]
      ring
    rw [expand, eq, pull f a ha, pull g b hb]
    ring
