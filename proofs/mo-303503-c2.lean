import OMAStatements.S_mo_303503_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open OMA.S_mo_303503_c2

private lemma solves {s : ℝ} {f : ℝ → ℝ} (h : dual s f) (hs : s = 1 ∨ s = -1) :
    ym f := by
  intro t
  refine ⟨(h t).differentiableAt, ?_⟩
  rw [show deriv f = fun x => s * f x * (1 - f x) from funext fun x => (h x).deriv]
  convert ((h t).const_mul s).mul ((h t).const_sub 1) using 1
  all_goals first | rfl | rcases hs with rfl | rfl <;> unfold force <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_303503_c2.main := by
  intro a b
  have rise (c : ℝ) : dual 1 (up c) := by
    intro x
    simpa only [up, mul_one, one_mul, Function.comp_def] using!
      (Real.hasDerivAt_sigmoid (x-c)).comp x ((hasDerivAt_id' x).sub_const c)
  have fall : dual (-1) (down b) := by
    intro x
    unfold down
    convert ((rise b) x).const_sub 1 using 1
    all_goals first | rfl | ring
  have hu := solves (rise a) (.inl rfl)
  have hd := solves fall (.inr rfl)
  have sumD : deriv (up a + down b) = deriv (up a) + deriv (down b) :=
    funext fun t => ((hu t).1.hasDerivAt.add (hd t).1.hasDerivAt).deriv
  have err (t : ℝ) :
      deriv (deriv (up a + down b)) t - force (up a t + down b t) =
        -6 * up a t * down b t * (up a t + down b t - 1) := by
    rw [sumD, ((hu t).2.add (hd t).2).deriv]
    unfold force
    all_goals first | rfl | ring
  refine ⟨rise a,fall,hu,hd,err,⟨?_,?_⟩,?_,?_,?_⟩
  · intro h
    have eq := err 0
    rw [(h 0).2.deriv, Pi.add_apply, sub_self] at eq
    have nu : 0 < up a 0 := Real.sigmoid_pos _
    have nd : 0 < down b 0 := sub_pos.mpr (Real.sigmoid_lt_one _)
    have hz := (mul_eq_zero.mp eq.symm).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) nu.ne') nd.ne')
    have hh : Real.sigmoid (0-a) = Real.sigmoid (0-b) := by
      unfold down up at hz
      linarith
    linarith [Real.sigmoid_injective hh]
  · rintro rfl
    rw [show up a + down a = fun _ => (1:ℝ) from funext fun t => by
      rw [Pi.add_apply, down]; ring]
    intro t
    exact ⟨differentiableAt_const _, by simpa [force] using
      (hasDerivAt_const t (0 : ℝ))⟩
  · intro t
    exact ⟨differentiableAt_const _, by
      norm_num [force]
      exact hasDerivAt_const _ _⟩
  · intro h
    have h0 := (h 0).deriv
    norm_num at h0
  · intro h
    have h0 := (h 0).deriv
    norm_num at h0
