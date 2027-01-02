import OMAStatements.S_arxiv_1903_04594_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_1903_04594_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_04594_c2.main := by
  intro X d p Y b vol n a R ha hr sym tri excess mono growth fraction
  have ap : 0 < a := by linarith
  have slope (x : X) (far : R ≤ d p x) : (a-2)*d p x < a*b x := by
    by_contra! bad
    let s := d p x / a
    have sp : 0 < s := div_pos (hr.trans_le far) ap
    have eq : s*a = d p x := div_mul_cancel₀ _ ap.ne'
    have low : b x ≤ d p x - 2*s := by
      apply (mul_le_mul_iff_right₀ ap).mp
      linarith
    let U := ball d p (d p x+s)
    have inside : ball d x s ⊆ U \ Y := by
      intro y hy
      change d x y < s at hy
      constructor
      · change d p y < d p x + s
        linarith [tri p x y]
      · intro ray
        linarith [excess x y ray]
    have outside : U ⊆ ball d x ((2*a+1)*s) := by
      intro y hy
      change d p y < d p x + s at hy
      change d x y < (2*a+1)*s
      linarith [tri x p y, sym x p]
    have q : 1 ≤ 2*a+1 := by linarith
    have upper : vol U ≤ (2*a+1)^n * vol (U \ Y) := by
      calc
        _ ≤ vol (ball d x ((2*a+1)*s)) := mono _ _ _ _ outside (fun _ h => h)
        _ ≤ _ := (growth x s _ sp q).trans (mul_le_mul_of_nonneg_left
          (mono _ _ p (d p x+s) inside (fun _ h => h.1))
          (pow_nonneg (by linarith) n))
    exact (fraction _ (by linarith : R ≤ d p x+s)).not_ge upper
  refine ⟨slope, ?_⟩
  intro t x h
  rcases le_total (d p x) R with near|far
  · exact le_max_of_le_left (mul_le_mul_of_nonneg_left near (by linarith))
  · exact le_max_of_le_right ((slope x far).le.trans (mul_le_mul_of_nonneg_left h ap.le))
