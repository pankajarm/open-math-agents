import OMAStatements.S_mo_365136_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Star.Basic

open OMA.S_mo_365136_c2

theorem OMA.solution : type_of% @OMA.S_mo_365136_c2.main := by
  intro G A _ _ _ _ R
  let f := fun x => R.conj (star x)
  have entry (x : A) (i j : G) : R.m (f x) i j = R.m x j i := by
    simp [f, R.realForm, R.adj]
  let T : A →ₗ[ℂ] A :=
    { toFun := f
      map_add' := by
        intro x y
        apply R.faithful
        intro i j
        simp only [entry, R.add]
      map_smul' := by
        intro c x
        apply R.faithful
        intro i j
        change R.m (f (c • x)) i j = R.m (c • f x) i j
        rw [entry, R.scale, R.scale, entry] }
  have tt (x : A) : f (f x) = x := by
    apply R.faithful
    intro i j
    rw [entry, entry]
  have mul (x y : A) : f (x*y) = f y * f x := by
    apply R.faithful
    intro i j
    rw [entry]
    apply R.unique _ _ _ (R.product x y j i)
    have p := R.product (f y) (f x) i j
    simp only [entry] at p
    simpa only [mul_comm] using p
  have left (g : G) : f (R.left g) = R.left g⁻¹ := by
    apply R.faithful
    intro i j
    rw [entry]
    by_cases e : j = g*i
    · rw [(R.regular g j i).1 e, (R.regular g⁻¹ i j).1 (by rw [e, inv_mul_cancel_left])]
    · rw [(R.regular g j i).2 e, (R.regular g⁻¹ i j).2]
      intro r
      exact e (by rw [r, mul_inv_cancel_left])
  have cc (a : A) (h : commutes R a) : commutes R (f a) := by
    intro g
    have p := congrArg f (h g⁻¹)
    rw [mul, mul, left, inv_inv] at p
    exact p.symm
  have bc (x : A) (h : bicommutant R x) : bicommutant R (f x) := by
    intro a ha
    have p := congrArg f (h (f a) (cc a ha))
    rw [mul, mul, tt] at p
    exact p.symm
  refine ⟨T, entry, tt, ?_, mul, left, fun x => ⟨fun h => ?_, bc x⟩⟩
  · intro x
    apply R.faithful
    intro i j
    change R.m (f (star x)) i j = R.m (star (f x)) i j
    rw [entry, R.adj, R.adj, entry]
  · have y := bc (f x) h
    rwa [tt] at y
