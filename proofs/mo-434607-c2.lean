import OMAStatements.S_mo_434607_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_434607_c2

private theorem positiveVolume (α dα g : V) (f : ℝ) :
    dot (f • α) (cross g α + f • dα) = f^2 * dot α dα := by
  simp [dot, cross]
  ring

private theorem plucker (u v : Four) : wedgeSquare u v = 0 := by
  simp [wedgeSquare, dot, cross]
  ring

private theorem sign (L : (S3 → ℝ) →+ ℝ) (a b : Form) :
    pair L a (-b) = -pair L a b := by
  have e : (fun p => dot (a p) ((-b) p)) = -(fun p => dot (a p) (b p)) := by
    funext p
    simp [dot]
    ring
  unfold pair
  rw [e, map_neg]

theorem OMA.solution : type_of% @OMA.S_mo_434607_c2.main := by
  intro α dα β dβ grad f jac φ hα hβ hf hj
  have pos (p : S3) : 0 < jac p := by
    have h := hj p
    rw [positiveVolume] at h
    have hv : 0 < jac p * dot (β (φ p)) (dβ (φ p)) := by
      rw [h]
      exact mul_pos (sq_pos_of_ne_zero (hf p)) (hα p)
    exact pos_of_mul_pos_left hv (hβ (φ p)).le
  refine ⟨pos, ?_⟩
  intro int₃ int₄ smooth D x y h0 stokes hx hy h
  obtain ⟨a,b,u,v,ha,hb,hda,hdb,hc⟩ := h pos
  have sq : (fun z => wedgeSquare (u z) (v z)) = 0 := by
    funext z
    exact plucker _ _
  rw [sq, h0] at hc
  have hx' : pair int₃ x (D x) = pair int₃ a (D a) := by
    calc
      _ = pair int₃ x (D a) := by rw [hda]
      _ = pair int₃ a (D x) := stokes x a hx ha
      _ = _ := by rw [hda]
  have hy' : pair int₃ y (D y) = pair int₃ b (D b) := by
    have hs := stokes y b hy hb
    rcases hdb with he | he
    · rwa [he] at hs ⊢
    · rw [he, sign] at hs ⊢
      linarith
  have eq := hx'.trans ((sub_eq_zero.mp hc).symm.trans hy'.symm)
  exact ⟨eq, fun k hk => by linarith⟩
