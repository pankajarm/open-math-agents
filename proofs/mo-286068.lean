import OMAStatements.S_mo_286068
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_286068 in
theorem OMA.carries_eq' (d f : Nat) (hd : 0 < d) : ∀ j, carries d f j = (j*f) / d := by
  intro j
  induction j with
  | zero => simp [carries]
  | succ j ih =>
    rw [carries, ih]
    have h1 : (j+1)*f = d*(j*f/d) + (j*f % d + f) := by
      have := Nat.div_add_mod (j*f) d
      rw [add_mul, one_mul]; omega
    rw [h1, Nat.mul_add_div hd]

open OMA.S_mo_286068 in
theorem OMA.restricted_eq' (d e f m : Nat) (hd : 0 < d) : restricted d e f m = (e*f)*m := by
  unfold restricted
  rw [OMA.carries_eq' d f hd, Nat.mul_div_cancel_left _ hd]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_286068.main := by
  refine ⟨fun d e f m hd => ⟨OMA.restricted_eq' d e f m hd, fun k => ?_⟩, ?_⟩
  · refine ⟨0, k, ?_⟩
    rw [OMA.restricted_eq' d e f m hd]
    ring
  · intro e f he hf Q cls cor hcls hcor m d hd
    have hd' : 0 < d * (e*f) := Nat.mul_pos hd (Nat.mul_pos he hf)
    have s1 : cls m d = cls ((e*f)*m) (d*(e*f)) :=
      hcls _ _ _ _ hd hd' ⟨0, 0, by ring⟩
    have := hcor m (d*(e*f)) hd'
    rw [OMA.restricted_eq' _ _ _ _ hd'] at this
    rw [s1]; exact this
