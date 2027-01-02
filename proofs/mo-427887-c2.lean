import OMAStatements.S_mo_427887_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_427887_c2

theorem OMA.solution : type_of% @OMA.S_mo_427887_c2.main := by
  intro n d Ω X ε A N α upper hN ha add cmp s u v hu hv eq ne R
  have one (z : Vec d) (j : Fin d) :
      (1+α)*|z j| ≤ α * N z + ∑ i, |z i| := by
    have h₁ : |z j| ≤ ∑ i, |z i| :=
      Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h₂ : |z j| ≤ N z := by
      have h : (z j)^2 ≤ ∑ i, (z i)^2 := Finset.single_le_sum
        (f := fun i => (z i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith only [h,(hN z).1,(hN z).2,sq_abs (z j)]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ ha]
  have pair (x y : Vec d) (e : response X x = response X y)
      (j : Fin d) (b c : ℝ) (hx : upper (R x) b) (hy : upper (R y) c) :
      (1+α)*|x j-y j| ≤ b+c := by
    apply cmp _ _ _ (add _ _ _ _ hx hy)
    intro ω
    dsimp only [R,mixedLoss,Pi.add_apply]
    rw [e]
    let p := A ω (response X y + ε ω)
    have t : |x j-y j| ≤ |(p-x) j| + |(p-y) j| := by
      simp only [Pi.sub_apply]
      rw [abs_sub_comm (p j) (x j)]
      exact abs_sub_le _ _ _
    refine le_trans (mul_le_mul_of_nonneg_left t (by linarith)) ?_
    rw [mul_add]
    exact add_le_add (one _ _) (one _ _)
  refine ⟨pair u v eq,?_⟩
  intro B
  have diff : ∃ j, u j ≠ v j := by
    apply Classical.byContradiction
    intro h
    exact ne (funext (fun j => Classical.byContradiction (fun hj => h ⟨j,hj⟩)))
  obtain ⟨j,hj⟩ := diff
  have hp : 0 < |u j-v j| := abs_pos.mpr (sub_ne_zero.mpr hj)
  let t := (2*|B|+1) / |u j-v j|
  have ht : 0 ≤ t := by unfold t; positivity
  have close (z : Vec d) : response X (t • z) = t • response X z := by
    funext i
    simp only [response,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm t]
  have scale (z : Vec d) (hz : sparse s z) : sparse s (t • z) := by
    obtain ⟨S,hs,hh⟩ := hz
    exact ⟨S,hs,fun i hi => by simp [hh i hi]⟩
  by_cases bx : upper (R (t • u)) B
  · refine ⟨t • v,scale v hv,?_⟩
    intro by'
    have p := pair (t • u) (t • v) (by rw [close,close,eq]) j B B bx by'
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,abs_of_nonneg ht] at p
    have val : t*|u j-v j| = 2*|B|+1 := div_mul_cancel₀ _ hp.ne'
    rw [val] at p
    nlinarith only [p,ha,abs_nonneg B,le_abs_self B]
  · exact ⟨t • u,scale u hu,bx⟩
