import OMAStatements.S_mo_220332_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_220332_c2

private theorem areaSq (a b : ℂ) :
    (star a*b-a*star b)^2 = -((4 * area a b^2 : ℝ) : ℂ) := by
  have h : star a*b-a*star b = 2 * (area a b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.star_def,area] <;> ring
  rw [h,mul_pow,Complex.I_sq]
  push_cast
  ring

private theorem metricEq (a b u v : ℂ) :
    logCoefficient a b u v =
      ((Complex.normSq (det a b u v) / (4 * area a b ^ 2) : ℝ) : ℂ) := by
  have n : (star a*v-u*star b)*(star u*b-a*star v) -
      (star a*b-a*star b)*(star u*v-u*star v) =
      -(Complex.normSq (det a b u v) : ℂ) := by
    rw [← Complex.mul_conj,det,← Complex.star_def,star_sub,star_mul,star_mul]
    ring
  unfold logCoefficient
  dsimp only
  rw [n,areaSq,neg_div_neg_eq,Complex.ofReal_div]

theorem OMA.solution : type_of% @OMA.S_mo_220332_c2.main := by
  refine ⟨?_,?_,?_⟩
  · intro I _ g w hw h
    rcases isEmpty_or_nonempty I with hi | hi
    · left
      have h0 : (∑ i, w i) = 0 := by simp
      have e : (g:ℝ) = 1 := by linarith
      exact ⟨by exact_mod_cast e,hi⟩
    · right
      have hp : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
      have g0 : (g:ℝ) < 1 := by linarith
      have h0 : g < 1 := by exact_mod_cast g0
      have hg : g = 0 := by omega
      exact ⟨hg,hi,by rw [hg,Nat.cast_zero] at h; linarith⟩
  · intro x t hx h1 ht f
    have h0 := sub_ne_zero.mpr h1
    have h2 := sub_ne_zero.mpr ht
    unfold PF legX leg
    field_simp
    ring
  · intro a b u v
    refine ⟨metricEq _ _ _ _,?_,?_⟩
    · intro hp hn
      rw [metricEq,Complex.ofReal_re,Complex.ofReal_im]
      exact ⟨div_pos (Complex.normSq_pos.mpr hn) (by positivity),rfl⟩
    · intro t w z hw hz
      calc
        _ = a * PF t b v z - b * PF t a u w := by unfold PF det; ring
        _ = 0 := by rw [hw,hz]; ring
