import OMAStatements.S_mo_336462_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open OMA.S_mo_336462_c2

theorem OMA.solution : type_of% @OMA.S_mo_336462_c2.main := by
  intro B _ S μ w hw hW hM
  have distrib (f : B → ℝ) (z : ℝ) (U : Finset B) :
      (∑ i ∈ U, f i) * z = ∑ i ∈ U, f i * z := by
    let L : ℝ →+ ℝ := ⟨⟨fun t => t * z, zero_mul z⟩, fun a b => add_mul a b z⟩
    exact map_sum L f U
  have single (hg : GibbsLaw S μ w) (x : B) (hx : x ∈ S) :
      μ x * (∑ i ∈ S, w i) = w x * (∑ i ∈ S, μ i) := by
    have h := hg {x} (Finset.singleton_subset_iff.mpr hx)
    rw [Finset.sum_singleton, Finset.sum_singleton] at h
    exact (div_eq_div_iff hM.ne' hW.ne').mp h
  have back (hc : ConformalLaw S μ w) : GibbsLaw S μ w := by
    have pair (x y : B) (hx : x ∈ S) (hy : y ∈ S) : μ y * w x = w y * μ x := by
      have hi : Set.InjOn (fun _ : B => y) (↑({x} : Finset B) : Set B) := by
        intro i h₁ j h₂ _
        exact (Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm
      have h := hc {x} (fun _ => y) (Finset.singleton_subset_iff.mpr hx) hi (fun _ _ => hy)
      rw [Finset.image_singleton, Finset.sum_singleton, Finset.sum_singleton,
        div_mul_eq_mul_div] at h
      exact (eq_div_iff (hw x hx).ne').mp h
    intro T hT
    rw [div_eq_div_iff hM.ne' hW.ne', distrib, distrib w]
    apply Finset.sum_congr rfl
    intro y hy
    rw [mul_comm (μ y), mul_comm (w y), distrib, distrib μ]
    apply Finset.sum_congr rfl
    intro x hx
    rw [mul_comm (w x), mul_comm (μ x)]
    exact pair x y hx (hT hy)
  refine ⟨⟨?_, back⟩, ?_⟩
  · intro hg T τ hT hi hτ
    rw [Finset.sum_image hi]
    apply Finset.sum_congr rfl
    intro x hx
    rw [div_mul_eq_mul_div, eq_div_iff (hw x (hT hx)).ne']
    apply mul_right_cancel₀ hW.ne'
    rw [mul_right_comm, single hg (τ x) (hτ x hx), mul_assoc (w (τ x)) (μ x),
      single hg x (hT hx), mul_assoc, mul_comm (∑ i ∈ S, μ i)]
  · intro hc x hx
    apply pos_of_mul_pos_left _ hW.le
    rw [single (back hc) x hx]
    exact mul_pos (hw x hx) hM
