import OMAStatements.S_mo_409354_c2
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open OMA.S_mo_409354_c2 Set
open scoped Topology

private noncomputable def V (k σ : ℝ) (u : State) : ℝ :=
  σ * (4*k+1) * (u 0)^2 + 4 * (u 1)^2 + 16*σ * (u 2)^2 +
  16*σ * (u 3)^2 + 2 * (u 0 * u 1)

private theorem norm_bound {k σ : ℝ} (hk : 1 ≤ k) (hs : 1 ≤ σ) (u : State)
    (i : Fin 4) : (u i)^2 ≤ V k σ u := by
  have h1 : 5 ≤ σ*(4*k+1) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (u 0))
  have h3 := mul_le_mul_of_nonneg_right hs (sq_nonneg (u 2))
  have h4 := mul_le_mul_of_nonneg_right hs (sq_nonneg (u 3))
  fin_cases i
  · change (u 0)^2 ≤ V k σ u
    unfold V
    nlinarith [sq_nonneg (u 0 + u 1)]
  · change (u 1)^2 ≤ V k σ u
    unfold V
    nlinarith [sq_nonneg (u 0 + u 1)]
  · change (u 2)^2 ≤ V k σ u
    unfold V
    nlinarith [sq_nonneg (u 0 + u 1)]
  · change (u 3)^2 ≤ V k σ u
    unfold V
    nlinarith [sq_nonneg (u 0 + u 1)]

private theorem forcing {k r σ : ℝ} (hk : 1 ≤ k) (hr : 0 < r)
    (hr' : r ≤ 1/4) (hs : 1 ≤ σ) (x X Y Z : ℝ)
    (h : σ*(4*k+1)*(2*x*X) + 4*(2*X*(σ*(Y-X-k*x))) +
      16*σ*(2*Y*(-Y+r*X-X*Z)) + 16*σ*(2*Z*(-Z+X*Y)) +
      2*(X*X + x*(σ*(Y-X-k*x))) = 0) :
    x = 0 ∧ X = 0 ∧ Y = 0 ∧ Z = 0 := by
  have hq : (8+32*r)*X*Y ≤ 4*X^2 + 16*Y^2 := by
    have hq := mul_nonneg (show 0 ≤ 1+4*r by linarith) (sq_nonneg (X-2*Y))
    have hq' := mul_nonneg (show 0 ≤ 1-4*r by linarith) (sq_nonneg X)
    have hq'' := mul_nonneg (show 0 ≤ 1-4*r by linarith) (sq_nonneg Y)
    linarith
  have haux : x^2 + X^2 + Y^2 + Z^2 ≤ 0 := by
    have hp : 0 ≤ σ := by linarith
    linarith only [h, mul_le_mul_of_nonneg_left hq hp,
      mul_nonneg hp (sq_nonneg (x-Y)), mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hk)) (sq_nonneg x),
      mul_le_mul_of_nonneg_right hs (sq_nonneg x), mul_le_mul_of_nonneg_right hs (sq_nonneg X),
      mul_le_mul_of_nonneg_right hs (sq_nonneg Y), mul_le_mul_of_nonneg_right hs (sq_nonneg Z),
      sq_nonneg X, sq_nonneg Y, sq_nonneg Z]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem OMA.solution : type_of% @OMA.S_mo_409354_c2.main := by
  intro k r σ hk hr hr' hs F hF hc u
  have hV : Continuous (V k σ) := by unfold V; fun_prop
  let S := {v : State | V k σ v ≤ V k σ u ∧ F v = F u}
  let R := V k σ u + 1
  have hS : IsCompact S := by
    apply isCompact_Icc.of_isClosed_subset
      (s := Icc (fun _ : Fin 4 => -R) (fun _ => R))
    · exact (isClosed_le hV continuous_const).inter (isClosed_eq hF continuous_const)
    · intro v hv
      have h1 : V k σ v ≤ V k σ u := hv.1
      constructor <;> intro i <;> dsimp [R] <;> nlinarith [norm_bound hk hs v i]
  obtain ⟨v, hv, hm⟩ := hS.exists_isMinOn ⟨u, le_rfl, rfl⟩ hV.continuousOn
  have hC : ContDiffAt ℝ 1 (field k r σ) v := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp [field] <;> fun_prop
  obtain ⟨γ, hγ, ε, he, hd⟩ :=
    hC.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hd' : ∀ᶠ t in 𝓝 0, HasDerivAt γ (field k r σ (γ t)) t :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hd
  have hmin : IsLocalMin (fun t => V k σ (γ t)) 0 := by
    filter_upwards [hc γ hd'] with t ht
    change V k σ (γ 0) ≤ V k σ (γ t)
    rw [hγ]
    by_cases hs' : V k σ (γ t) ≤ V k σ u
    · exact hm (show γ t ∈ S from ⟨hs', by rw [ht, hγ, hv.2]⟩)
    · exact hv.1.trans (le_of_not_ge hs')
  have hd0 := hasDerivAt_pi.mp hd'.self_of_nhds
  have heq := hmin.hasDerivAt_eq_zero
    ((((((hd0 0).pow 2).const_mul (σ*(4*k+1))).add (((hd0 1).pow 2).const_mul 4)).add
      (((hd0 2).pow 2).const_mul (16*σ))).add
      (((hd0 3).pow 2).const_mul (16*σ)) |>.add (((hd0 0).mul (hd0 1)).const_mul 2))
  norm_num [hγ, field] at heq
  have hv0 := forcing hk hr hr' hs (v 0) (v 1) (v 2) (v 3) heq
  have hzero : v = 0 := by
    funext i
    fin_cases i <;> simp [hv0.1, hv0.2.1, hv0.2.2.1, hv0.2.2.2]
  exact hv.2.symm.trans (congrArg F hzero)
