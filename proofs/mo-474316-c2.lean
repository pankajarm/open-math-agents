import OMAStatements.S_mo_474316_c2
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_474316_c2

private lemma daCal (n : ℕ) (x : ℝ) : HasDerivAt (a n) (n : ℝ) x := by
  simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul (n : ℝ)).const_add 1

private lemma dsCal (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    deriv (s n) x = a n x ^ (n-1) * a (n*(n+1)) x := by
  have h := ((hasDerivAt_id' x).fun_mul ((daCal n x).fun_pow n)).deriv
  unfold s
  rw [h]
  have he : a n x ^ n = a n x ^ (n-1) * a n x := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [he]
  unfold a
  push_cast
  ring

private lemma radialSlope (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 ≤ x) :
    0 < deriv (s n) x ∧ s n x * deriv (φ n) x / deriv (s n) x = x := by
  have ha : 0 < a n x := by unfold a; positivity
  have hb : 0 < a (n*(n+1)) x := by unfold a; positivity
  have hs : 0 < deriv (s n) x := by rw [dsCal n hn]; positivity
  refine ⟨hs, (div_eq_iff hs.ne').mpr ?_⟩
  have hp : deriv (φ n) x = (n : ℝ) + 1 - n / a n x :=
    (((daCal n x).fun_add (hasDerivAt_id' x)).fun_sub ((daCal n x).log ha.ne')).deriv
  rw [hp, dsCal n hn]
  unfold s
  have he : a n x ^ n = a n x ^ (n-1) * a n x := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [he]
  field_simp
  unfold a
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_474316_c2.main := by
  intro n hn
  refine ⟨?_, radialSlope n hn, ?_⟩
  · intro t z w u hu hz
    unfold fiber
    rw [mul_pow, div_pow]
    constructor <;> field_simp
  constructor
  · rintro ⟨C, h⟩
    have hc := h 0 le_rfl
    rw [dsCal n hn] at hc
    simp [a] at hc
    have he : ∀ x ∈ Set.Ici (0 : ℝ),
        a (n+1) x ^ n = a n x ^ (n-1) * a (n*(n+1)) x := by
      intro x hx
      simpa [dsCal n hn, show C = 1 by linarith] using h x hx
    have h₁ := ((daCal (n+1) 0).fun_pow n).hasDerivWithinAt (s := Set.Ici 0)
    have h₂ := (((daCal n 0).fun_pow (n-1)).fun_mul
      (daCal (n*(n+1)) 0)).hasDerivWithinAt (s := Set.Ici 0)
    have h₃ := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h₁
      (h₂.congr_of_mem he (Set.mem_Ici.mpr le_rfl))
    simp [a, Nat.cast_sub hn] at h₃
    have hne := h₃.resolve_right (by omega)
    have hn'' : (n : ℝ) = 1 := by linarith
    exact_mod_cast hn''
  · intro h
    subst n
    refine ⟨1, fun x _ => ?_⟩
    rw [dsCal 1 le_rfl]
    norm_num [a]
