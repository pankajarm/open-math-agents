import OMAStatements.S_mo_443214_c2
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Order.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_443214_c2

theorem OMA.solution : type_of% @OMA.S_mo_443214_c2.main := by
  intro A R K _ _ _ _ π ι hs hn v hv
  have unique (w : A → K) (hw : ultra w) (he : ∀ x, w (ι x) = v x) (x : A) :
      w x = v (π x) := by
    obtain ⟨w0,w1,pos,mul,add⟩ := hw
    have kill (y : A) (hy : π y = 0) : w y = 0 := by
      obtain ⟨n,h⟩ := hn y hy
      have hp (k : ℕ) : w (y^k) = w y ^ k := by
        induction k with
        | zero => rw [pow_zero, pow_zero, w1]
        | succ k ih => rw [pow_succ, mul, ih, pow_succ]
      apply eq_zero_of_pow_eq_zero (n := n)
      rw [← hp, h, w0]
    have le (a b : A) (h : π a = π b) : w a ≤ w b := by
      have t := add (a-b) b
      rw [sub_add_cancel, kill (a-b) (by rw [map_sub,h,sub_self]), max_eq_right (pos b)] at t
      exact t
    rw [← he]
    exact le_antisymm (le _ _ (hs _).symm) (le _ _ (hs _))
  refine ⟨⟨fun x => v (π x), ⟨?_, fun r => congrArg v (hs r)⟩,
    fun w hw => funext (unique w hw.1 hw.2)⟩, unique⟩
  obtain ⟨h0,h1,pos,mul,add⟩ := hv
  exact ⟨(congrArg v (map_zero π)).trans h0, (congrArg v (map_one π)).trans h1, fun _ => pos _,
    fun x y => (congrArg v (map_mul π x y)).trans (mul _ _), fun x y => by change v (π (x+y)) ≤ _; rw [map_add]; exact add _ _⟩
