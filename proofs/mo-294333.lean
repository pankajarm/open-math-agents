import OMAStatements.S_mo_294333
import Mathlib

-- Credit: @pankajarm

open MeasureTheory

namespace OMA.X199w1C

open OMA.S_mo_294333

theorem part1 (n : ℕ) (Λ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (a u v : (Fin n → ℝ) → ℝ)
      (x : Fin n → ℝ)
      (hΛ : (Λ x).IsSymm)
      (hu : ∀ i : Fin n, DifferentiableAt ℝ (fun t : ℝ => u (Function.update x i t)) (x i))
      (hv : ∀ i : Fin n, DifferentiableAt ℝ (fun t : ℝ => v (Function.update x i t)) (x i))
      (hfu : ∀ i : Fin n, DifferentiableAt ℝ (fun t : ℝ => flux Λ u (Function.update x i t) i) (x i))
      (hfv : ∀ i : Fin n, DifferentiableAt ℝ (fun t : ℝ => flux Λ v (Function.update x i t) i) (x i)) :
      v x * ellipticOp Λ a u x - u x * ellipticOp Λ a v x =
        divOp (fun y i => v y * flux Λ u y i - u y * flux Λ v y i) x := by
  have hterm : ∀ i : Fin n,
      partialDeriv i (fun y => v y * flux Λ u y i - u y * flux Λ v y i) x =
        (partialDeriv i v x * flux Λ u x i + v x * partialDeriv i (fun y => flux Λ u y i) x) -
        (partialDeriv i u x * flux Λ v x i + u x * partialDeriv i (fun y => flux Λ v y i) x) := by
    intro i
    have h := ((hv i).hasDerivAt.mul (hfu i).hasDerivAt).sub ((hu i).hasDerivAt.mul (hfv i).hasDerivAt)
    simp only [Function.update_eq_self] at h
    exact h.deriv
  unfold divOp
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  unfold ellipticOp divOp
  have hsym : ∑ i : Fin n, partialDeriv i v x * flux Λ u x i =
      ∑ i : Fin n, partialDeriv i u x * flux Λ v x i := by
    unfold flux
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : Λ x j i = Λ x i j := hΛ.apply i j
    rw [this]; ring
  rw [hsym, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem part2 (a b : ℝ) (u v lam q : ℝ → ℝ)
      (hu : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ u x)
      (hv : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ v x)
      (hlu : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ (fun t => lam t * deriv u t) x)
      (hlv : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ (fun t => lam t * deriv v t) x)
      (hint : IntervalIntegrable
        (fun x => v x * (deriv (fun t => lam t * deriv u t) x - q x * u x) -
          u x * (deriv (fun t => lam t * deriv v t) x - q x * v x))
        volume a b) :
      ∫ x in a..b,
        (v x * (deriv (fun t => lam t * deriv u t) x - q x * u x) -
          u x * (deriv (fun t => lam t * deriv v t) x - q x * v x)) =
        (v b * (lam b * deriv u b) - u b * (lam b * deriv v b)) -
        (v a * (lam a * deriv u a) - u a * (lam a * deriv v a)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => v x * (lam x * deriv u x) - u x * (lam x * deriv v x)) (fun x hx => ?_) hint
  have h := ((hv x hx).hasDerivAt.mul (hlu x hx).hasDerivAt).sub
    ((hu x hx).hasDerivAt.mul (hlv x hx).hasDerivAt)
  refine h.congr_deriv ?_
  ring

end OMA.X199w1C

theorem OMA.solution : type_of% @OMA.S_mo_294333.main :=
  ⟨fun n Λ a u v x hΛ hu hv hfu hfv => OMA.X199w1C.part1 n Λ a u v x hΛ hu hv hfu hfv,
   fun a b u v lam q hu hv hlu hlv hint => OMA.X199w1C.part2 a b u v lam q hu hv hlu hlv hint⟩
