import OMAStatements.S_mo_303977_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_303977_c2

theorem OMA.solution : type_of% @OMA.S_mo_303977_c2.main := by
  intro Q Z I W hQ hZ median one zero var pos w μ σ
  have hs : 0 < σ := by
    have h : 0 < I (fun t => (Q t-Q (1/2)) * (Z t-0)) := by
      apply pos
      intro t ht ht' ne
      rw [show Z t-0 = Z t-Z (1/2) by rw [median]]
      rcases lt_or_gt_of_ne ne with h|h
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hQ _ _ ht h (by norm_num)))
          (sub_neg.mpr (hZ _ _ ht h (by norm_num)))
      exact mul_pos (sub_pos.mpr (hQ _ _ (by norm_num) h ht'))
        (sub_pos.mpr (hZ _ _ (by norm_num) h ht'))
    have f : (fun t => (Q t-Q (1/2)) * (Z t-0)) =
        (fun t => Q t*Z t) - Q (1/2) • Z := by
      funext t
      simp [sub_mul]
    rw [f,map_sub,map_smul,zero,smul_zero,sub_zero] at h
    exact h
  have expand (m s : ℝ) (ps : 0 < s) :
      W m s = I (fun t => Q t ^ 2) - μ^2 - σ^2 + (m-μ)^2 + (s-σ)^2 := by
    have f : (fun t => (Q t-(m+s*Z t))^2) =
        (fun t => Q t ^ 2) - (2*m) • Q -
        (2*s) • (fun t => Q t * Z t) + m^2 • (fun _ : ℝ => (1 : ℝ)) +
        (2*m*s) • Z + s^2 • (fun t => Z t ^ 2) := by
      funext t
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [w m s ps,f]
    simp only [map_add,map_sub,map_smul,one,zero,var,smul_eq_mul,μ,σ]
    ring
  have best := expand μ σ hs
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at best
  refine ⟨hs,best,?_⟩
  intro m s ps
  have eq : W m s = W μ σ + (m-μ)^2 + (s-σ)^2 := by rw [expand m s ps,best]
  rw [eq]
  refine ⟨rfl,by linarith [sq_nonneg (m-μ),sq_nonneg (s-σ)],?_⟩
  constructor
  · intro h
    have z : (m-μ)^2 = 0 := by linarith [sq_nonneg (m-μ),sq_nonneg (s-σ)]
    have zz : (s-σ)^2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp z),sub_eq_zero.mp (sq_eq_zero_iff.mp zz)⟩
  rintro ⟨rfl,rfl⟩
  simp
