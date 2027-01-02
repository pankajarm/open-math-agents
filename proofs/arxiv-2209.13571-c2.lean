import OMAStatements.S_arxiv_2209_13571_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2209_13571_c2

set_option maxHeartbeats 850000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_13571_c2.main := by
  intro X _ w H E norm hw hH h1 fourth
  have cs (u v z : X → ℝ) (hu : ∀ x, 0 ≤ u x) (pos : 0 < E u)
      (hv : ∀ x, v x = u x * H x) (hz : ∀ x, z x = u x * (H x)^2) :
      (E v)^2 ≤ E u * E z := by
    let A := E u
    let B := E v
    have point (x : X) : 0 ≤ A^2*(w x*z x) + B^2*(w x*u x) -
        (2*A*B)*(w x*v x) := by
      rw [hv, hz]
      linarith [mul_nonneg (mul_nonneg (hw x) (hu x)) (sq_nonneg (A*H x-B))]
    have t := Finset.sum_nonneg (s := Finset.univ) (fun x _ => point x)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at t
    change 0 ≤ A^2*E z + B^2*A - (2*A*B)*B at t
    apply le_of_mul_le_mul_left _ pos
    change A*B^2 ≤ A*(A*E z)
    linarith
  have one : E (fun _ => 1) = 1 := by simpa [E] using norm
  have low := cs (fun _ => 1) H (fun x => (H x)^2) (fun _ => by norm_num)
    (by rw [one]; norm_num) (fun _ => by simp) (fun _ => by simp)
  rw [one, one_mul] at low
  have pos := lt_of_lt_of_le (pow_pos h1 2) low
  have a := cs H (fun x => (H x)^2) (fun x => (H x)^3) hH h1
    (fun _ => by ring) (fun _ => by ring)
  have b := cs (fun x => (H x)^2) (fun x => (H x)^3) (fun x => (H x)^4)
    (fun _ => sq_nonneg _) pos (fun _ => by ring) (fun _ => by ring)
  refine ⟨low, ?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos pos 3)
  have step := mul_self_le_mul_self (sq_nonneg _) a
  have high := b.trans (mul_le_mul_of_nonneg_left fourth pos.le)
  linarith [mul_le_mul_of_nonneg_left high (sq_nonneg (E H))]
