import OMAStatements.S_mo_143399
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by
  intro K _ h2 a b t α ha hb hα
  let q : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b :=
    { i := !![0, a; 1, 0]
      j := !![α, -a * t; t, -α]
      k := !![a * t, -a * α; α, -a * t]
      i_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_j := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination hα
      i_mul_j := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  have hinj : Function.Injective q.liftHom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : q.lift x = 0 := hx
    simp only [QuaternionAlgebra.Basis.lift, q] at hx'
    have e00 := congrFun (congrFun hx' 0) 0
    have e01 := congrFun (congrFun hx' 0) 1
    have e10 := congrFun (congrFun hx' 1) 0
    have e11 := congrFun (congrFun hx' 1) 1
    simp [Matrix.algebraMap_eq_diagonal] at e00 e01 e10 e11
    have hre : x.re = 0 := by
      have : 2 * x.re = 0 := by linear_combination e00 + e11
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2
      · exact h
    have hs : x.imJ * t + x.imK * α = 0 := by
      have : 2 * a * (x.imJ * t + x.imK * α) = 0 := by linear_combination a * e10 - e01
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (mul_ne_zero h2 ha)
      · exact h
    have hr : x.imJ * α + x.imK * a * t = 0 := by linear_combination e00 - hre
    have hI : x.imI = 0 := by linear_combination e10 - hs
    have hJ : x.imJ * b = 0 := by linear_combination α * hr - a * t * hs - x.imJ * hα
    have hK : x.imK * b = 0 := by linear_combination α * hs - t * hr - x.imK * hα
    ext
    · simpa using hre
    · simpa using hI
    · simpa using (mul_eq_zero.mp hJ).resolve_right hb
    · simpa using (mul_eq_zero.mp hK).resolve_right hb
  have hsurj : Function.Surjective q.liftHom.toLinearMap := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hinj
    · rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]; simp
  exact ⟨AlgEquiv.ofBijective q.liftHom ⟨hinj, hsurj⟩⟩

