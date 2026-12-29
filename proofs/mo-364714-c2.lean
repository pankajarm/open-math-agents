import OMAStatements.S_mo_364714_c2
import Mathlib

namespace MO364714C2

open OMA.S_mo_364714_c2
open scoped Matrix

/-- The unit vector proportional to `(1, t, t^2)`. -/
noncomputable def uu (t : ℝ) : Vec := (Real.sqrt (1 + t ^ 2 + t ^ 4))⁻¹ • ![1, t, t ^ 2]

lemma npos (t : ℝ) : 0 < 1 + t ^ 2 + t ^ 4 := by positivity

lemma cpos (t : ℝ) : 0 < (Real.sqrt (1 + t ^ 2 + t ^ 4))⁻¹ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (npos t))

lemma uu_inj : Function.Injective uu := by
  intro t s h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [uu, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    at h0 h1
  rw [h0] at h1
  exact mul_left_cancel₀ (cpos s).ne' h1

lemma uu_ne_neg (t s : ℝ) : uu s ≠ -uu t := by
  intro h
  have h0 := congrFun h 0
  simp only [uu, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
  have := cpos s
  have := cpos t
  linarith

lemma uu_unit (t : ℝ) : uu t ⬝ᵥ uu t = 1 := by
  have hs : Real.sqrt (1 + t ^ 2 + t ^ 4) ^ 2 = 1 + t ^ 2 + t ^ 4 := Real.sq_sqrt (npos t).le
  have hne : Real.sqrt (1 + t ^ 2 + t ^ 4) ≠ 0 := (Real.sqrt_pos.mpr (npos t)).ne'
  simp only [uu, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
  field_simp
  rw [hs]

lemma e_dot_uu (a : Vec) (t : ℝ) :
    a ⬝ᵥ uu t = (Real.sqrt (1 + t ^ 2 + t ^ 4))⁻¹ * (a 0 + a 1 * t + a 2 * t ^ 2) := by
  simp only [uu, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
  ring

/-- The parameters at which some `e i` is orthogonal to `uu t`. -/
def bad (e : Fin 3 → Vec) : Set ℝ := {t | ∃ i, e i 0 + e i 1 * t + e i 2 * t ^ 2 = 0}

lemma bad_finite (e : Fin 3 → Vec) (he : ∀ i, e i ⬝ᵥ e i = 1) : (bad e).Finite := by
  have : bad e = ⋃ i, {t | e i 0 + e i 1 * t + e i 2 * t ^ 2 = 0} := by
    ext t; simp [bad]
  rw [this]
  refine Set.finite_iUnion fun i => ?_
  set p : Polynomial ℝ :=
    Polynomial.C (e i 0) + Polynomial.C (e i 1) * Polynomial.X
      + Polynomial.C (e i 2) * Polynomial.X ^ 2 with hp
  have hp0 : p ≠ 0 := by
    intro h0
    have c0 : p.coeff 0 = e i 0 := by simp [hp]
    have c1 : p.coeff 1 = e i 1 := by simp [hp]
    have c2 : p.coeff 2 = e i 2 := by simp [hp]
    rw [h0] at c0 c1 c2
    simp only [Polynomial.coeff_zero] at c0 c1 c2
    have h := he i
    simp only [dotProduct, Fin.sum_univ_three] at h
    rw [← c0, ← c1, ← c2] at h
    norm_num at h
  refine (p.roots.toFinset.finite_toSet).subset ?_
  intro t ht
  have ht : e i 0 + e i 1 * t + e i 2 * t ^ 2 = 0 := ht
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
  simp [hp, ht]

lemma sol (e : Fin 3 → Vec) (t : ℝ) (ht : t ∉ bad e) : IsSolution e 0 0 (uu t) 0 := by
  refine ⟨by simp, uu_unit t, fun i => ⟨?_, by simp⟩⟩
  rw [e_dot_uu]
  refine mul_ne_zero (cpos t).ne' ?_
  intro h
  exact ht ⟨i, h⟩

end MO364714C2

theorem OMA.solution : type_of% @OMA.S_mo_364714_c2.main := by
  intro e he
  have hinf : (MO364714C2.bad e)ᶜ.Infinite := (MO364714C2.bad_finite e he).infinite_compl
  refine ⟨0, ?_, ?_⟩
  · refine ((hinf.image MO364714C2.uu_inj.injOn)).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨0, 0, MO364714C2.sol e t ht⟩
  · obtain ⟨t, ht, s, hs, hts⟩ := hinf.nontrivial
    exact ⟨0, 0, MO364714C2.uu t, MO364714C2.uu s, 0, 0, MO364714C2.sol e t ht, MO364714C2.sol e s hs,
      fun h => hts (MO364714C2.uu_inj h).symm, MO364714C2.uu_ne_neg t s⟩
