import OMAStatements.S_mo_397315_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Set.Basic

open OMA.S_mo_397315_c2

theorem OMA.solution : type_of% @OMA.S_mo_397315_c2.main := by
  intro H E zero ez nn peak sec
  have bound (u : Fn) (hu : H u) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      4*u x ^ 2 ≤ E u := by
    obtain ⟨a,b,h,ha,hb⟩ := sec u hu x hx
    have p : u x ^ 2 ≤ x * (1-x) * E u := by
      rw [h]
      linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hx.2.le),
        mul_le_mul_of_nonneg_left hb hx.1.le]
    linarith [mul_nonneg (sq_nonneg (2*x-1)) (nn u hu)]
  have nonempty (A : Set ℝ) (sub : A ⊆ Set.Ioo (0 : ℝ) 1)
      (ne : A.Nonempty) (u : Fn) (hu : H u) (h : trial A u) : 4 ≤ E u := by
    obtain ⟨x,hx⟩ := ne
    nlinarith [bound u hu x (sub hx),h x hx]
  have small (A : Set ℝ) (sub : A ⊆ Set.Ioo (0 : ℝ) 1)
      (h : polar H E A) : A = ∅ := by
    obtain ⟨u,hu,t,lt⟩ := h 4 (by norm_num)
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact lt.not_ge (nonempty A sub ⟨x,hx⟩ u hu t)
  refine ⟨nonempty,?_,?_⟩
  · intro μ ν σ hμ
    constructor
    · rintro ⟨sum,hs,_,Z,sub,hz,s⟩
      have z : σ = 0 := by
        funext A
        rw [s A,small Z sub hz,Set.inter_empty,hs];rfl
      subst σ
      exact ⟨funext (fun A => by simpa using (sum A).symm),rfl⟩
    rintro ⟨rfl,rfl⟩
    refine ⟨by simp,rfl,?_,∅,Set.empty_subset _,?_,by simp⟩
    · intro A s t
      rwa [small A s t]
    intro ε hε
    exact ⟨0,zero,by simp [trial],by rwa [ez]⟩
  intro L J m hL hJ
  have est (A : Fn →ₗ[ℝ] ℝ) (r : ℝ) (h : massBound H A r) (u : Fn) (hu : H u) :
      4*(A u)^2 ≤ r^2 * E u := by
    obtain ⟨x,hx,att⟩ := peak u hu
    have t := h.2 u hu _ att
    have p := mul_self_le_mul_self (abs_nonneg _) t
    rw [← sq,← sq,sq_abs,mul_pow,sq_abs] at p
    linarith [mul_le_mul_of_nonneg_left (bound u hu x hx) (sq_nonneg r)]
  refine ⟨est L m hL,?_⟩
  intro c u hu
  refine est _ _ ?_ u hu
  refine ⟨add_nonneg hL.1 (abs_nonneg _),?_⟩
  intro f hf C h
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,add_mul]
  refine (abs_sub _ _).trans (add_le_add (hL.2 f hf C h) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using hJ.2 f hf C h) (abs_nonneg _)
