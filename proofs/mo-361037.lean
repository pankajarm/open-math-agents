import OMAStatements.S_mo_361037
import Mathlib

namespace W238B

open MeasureTheory Set

theorem key (F G r : ℝ → ℝ) (I1 : ℝ) (hI : I1 ≠ 0)
    (hr : ∀ x ∈ Ioo (0 : ℝ) 1, G x * r x = F x) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    F s / ∫ x in Ioo (0 : ℝ) 1, F x =
      (G s / I1 * r s) / ∫ x in Ioo (0 : ℝ) 1, G x / I1 * r x := by
  have h1 : (∫ x in Ioo (0 : ℝ) 1, G x / I1 * r x) = ∫ x in Ioo (0 : ℝ) 1, F x / I1 := by
    refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    show G x / I1 * r x = F x / I1
    rw [← hr x hx]; ring
  rw [h1, integral_div]
  have h2 : G s / I1 * r s = F s / I1 := by rw [← hr s hs]; ring
  rw [h2, div_div_div_cancel_right₀ hI]

end W238B

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_361037.main := by
  intro f μ normalize post poisson binomial
  refine ⟨?_, ?_⟩
  · intro lam k _ hI s hs
    exact W238B.key (fun x => f x * (Real.exp (-lam * x) * x ^ k))
      (fun x => f x * (Real.exp (-lam * x) * x ^ 1)) (fun x => x ^ k / x) _ hI
      (fun x hx => by
        have hx0 : x ≠ 0 := ne_of_gt hx.1
        field_simp)
      s hs
  · intro n k _ _ hI s hs
    exact W238B.key (fun x => f x * (x ^ k * (1 - x) ^ (n - k)))
      (fun x => f x * (x ^ 1 * (1 - x) ^ (n - 1)))
      (fun x => x ^ k * (1 - x) ^ (n - k) / (x * (1 - x) ^ (n - 1))) _ hI
      (fun x hx => by
        have hx0 : x ≠ 0 := ne_of_gt hx.1
        have hx1 : 1 - x ≠ 0 := by have := hx.2; intro h; linarith
        field_simp)
      s hs
