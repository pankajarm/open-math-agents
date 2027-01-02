import OMAStatements.S_mo_490784_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open OMA.S_mo_490784_c2

theorem OMA.solution : type_of% @OMA.S_mo_490784_c2.main := by
  intro G _ S _ hs K _ u eps tr eu tu pairing
  classical
  let N : ℝ := Fintype.card S
  have hN : 1 < N := by dsimp [N]; exact_mod_cast hs
  have nz := (zero_lt_one.trans hN).ne'
  let f : G → ℝ := fun x => if x ∈ S then N⁻¹ else 0
  have onS (s : S) : f s = N⁻¹ := if_pos s.property
  have h : Proj S f := by
    refine ⟨fun x hx => if_neg hx, ?_, ?_⟩
    · intro x
      simp [f]
    intro x
    have move (s : S) : f ((s:G)⁻¹ * x) = f x := by
      have iff : (s:G)⁻¹*x ∈ S ↔ x ∈ S := by
        constructor
        · intro hx
          simpa using S.mul_mem s.property hx
        exact fun hx => S.mul_mem (S.inv_mem s.property) hx
      simp [f,iff]
    simp only [move,onS,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change N * (N⁻¹ * f x) = f x
    rw [← mul_assoc, mul_inv_cancel₀ nz, one_mul]
  obtain ⟨p,ep,tp⟩ := pairing f h
  have ep1 : eps p = 1 := by
    rw [ep]
    simp only [onS,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ nz
  have tp1 : tr p = N⁻¹ := tp.trans (if_pos S.one_mem)
  have indep (m n : ℤ) (rel : m • u = n • p) : m = 0 ∧ n = 0 := by
    have a := congrArg eps rel
    have b := congrArg tr rel
    simp only [map_zsmul, zsmul_eq_mul, eu, tu, ep1, tp1, mul_one] at a b
    have hn : (n:ℝ) = 0 := by
      rw [a] at b
      apply (mul_eq_zero.mp (show (n:ℝ)*(N-1) = 0 by
        rw [mul_sub, mul_one, sub_eq_zero]
        exact (eq_mul_inv_iff_mul_eq₀ nz).mp b)).resolve_right
      exact sub_ne_zero.mpr hN.ne'
    exact ⟨by exact_mod_cast a.trans hn, by exact_mod_cast hn⟩
  refine ⟨⟨p,ep1,tp1,indep⟩,?_⟩
  rintro ⟨e⟩
  have eq : e p • u = e u • p := by
    apply e.injective
    simp only [map_zsmul,zsmul_eq_mul,Int.cast_id,mul_comm]
  have hp0 : p = 0 := e.injective ((indep _ _ eq).1.trans (map_zero e).symm)
  simp [hp0] at ep1
