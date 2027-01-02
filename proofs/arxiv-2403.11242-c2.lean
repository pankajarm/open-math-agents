import OMAStatements.S_arxiv_2403_11242_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2403_11242_c2

private theorem optimize (ε x y : ℝ) (ep : 0 < ε) (yn : 0 ≤ y)
    (h : ∀ t : ℝ, -(ε/2) ≤ t*x+t^2*y/2) : x^2 ≤ ε*y := by
  by_cases zero : x = 0
  · rw [zero,zero_pow (by decide)]
    exact mul_nonneg ep.le yn
  let t := -ε/x
  have tx : t*x = -ε := div_mul_cancel₀ _ zero
  have lower : ε ≤ t^2*y := by linarith only [h t,tx]
  apply le_of_mul_le_mul_left _ ep
  have eq : t^2*x^2 = ε^2 := by rw [←mul_pow,tx,neg_sq]
  have b := mul_le_mul_of_nonneg_right lower (sq_nonneg x)
  linarith only [b,congrArg (fun z => z*y) eq]

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_11242_c2.main := by
  intro J X _ _ a m f l D θ u _ binary sym pos E maximum _
  have expand (χ) (hχ : χ ∈ D) (w : X) (t : ℝ) :
      E χ (u+t • w) = E χ u + t*(a χ u w - l*m χ w + f w) + t^2*a χ w w/2 := by
    unfold E energy
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [sym χ hχ w u]
    ring
  constructor
  · intro close ε ep
    obtain ⟨χ,hχ,test⟩ := close (ε/2) (half_pos ep)
    have up : E χ u ≤ E θ u := by
      apply maximum
      intro i
      rcases binary χ hχ i with z|z <;> rw [z] <;> simp
    refine ⟨χ,hχ,by linarith [test u],?_⟩
    intro w
    apply optimize ε _ _ ep (pos χ hχ w)
    intro t
    have h := test (u+t • w)
    rw [expand _ hχ] at h
    linarith only [up,h]
  · intro recover ε ep
    obtain ⟨χ,hχ,loss,bound⟩ := recover (ε/2) (half_pos ep)
    refine ⟨χ,hχ,?_⟩
    intro v
    let w := v-u
    let R := a χ u w - l*m χ w + f w
    have sq : R^2 ≤ (ε/2)*a χ w w := bound w
    have estimate : -(ε/2) ≤ R + a χ w w/2 := by
      apply le_of_mul_le_mul_left _ ep
      linarith only [sq,sq_nonneg (R+ε/2),sq_nonneg ε]
    have eq := expand χ hχ w 1
    rw [one_smul,show u+w = v from add_sub_cancel _ _] at eq
    unfold R at estimate
    linarith only [loss,estimate,eq]
