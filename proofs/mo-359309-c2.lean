import OMAStatements.S_mo_359309_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_359309_c2

namespace TraceMultiplicity

variable {K : Type} [Field K]

private lemma shift (c : K → K) (a : K) (L : List K) (r : ℕ) :
    powerSum (fun x => c x * (x - a)) L r =
      powerSum c L (r+1) - a * powerSum c L r := by
  induction L with
  | nil => simp [powerSum]
  | cons x xs ih =>
    simp only [powerSum, ih, pow_succ]
    ring

private lemma firstDiff (c : K → K) (L : List K) (r : ℕ) :
    powerSum (fun x => c x * (x - 1) * x) L r =
      powerSum c L (r+1+1) - powerSum c L (r+1) := by
  induction L with
  | nil => simp [powerSum]
  | cons x xs ih =>
    simp only [powerSum, ih, pow_succ]
    ring

private lemma isolate (q : K) (L : List K) (c : K → K) (A : K)
    (h : ∀ r : ℕ, powerSum c L r = A * q ^ r) :
    ∃ z : ℤ, A = (z : K) * c q := by
  induction L generalizing c A with
  | nil =>
    refine ⟨0, ?_⟩
    simpa [powerSum] using (h 0).symm
  | cons x xs ih =>
    by_cases hx : x = q
    · subst x
      have htail (r : ℕ) : powerSum c xs r = (A - c q) * q ^ r := by
        rw [sub_mul, ← h, powerSum, add_sub_cancel_left]
      obtain ⟨z, hz⟩ := ih c _ htail
      refine ⟨z+1, ?_⟩
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← hz, sub_add_cancel]
    · have htail (r : ℕ) :
          powerSum (fun t => c t * (t-x)) xs r = A * (q-x) * q ^ r := by
        have hh := shift c x (x :: xs) r
        rw [h, h, powerSum, sub_self, mul_zero, zero_mul, zero_add] at hh
        rw [hh, pow_succ]
        ring
      obtain ⟨z, hz⟩ := ih _ _ htail
      refine ⟨z, mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hx)) ?_⟩
      rw [hz, mul_assoc]

end TraceMultiplicity

open TraceMultiplicity

theorem OMA.solution : type_of% @OMA.S_mo_359309_c2.main := by
  classical
  intro K _ _ q h0 h1 d
  constructor
  · rintro ⟨L, m, h⟩
    let c (x : K) := 2 * (m x : K)
    have hd (r : ℕ) : powerSum (fun x => c x * (x - 1) * x) L r =
        ((d : K) * (q - 1) * q) * q ^ r := by
      rw [firstDiff]
      unfold c
      rw [h, h, pow_succ, pow_succ]
      ring
    obtain ⟨z, hz⟩ := isolate q L _ _ hd
    unfold c at hz
    have he : (d : K) = 2 * ((z : K) * (m q : K)) := by
      apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h1) h0)
      calc
        _ = (d : K) * (q - 1) * q := by ring
        _ = _ := hz
        _ = _ := by ring
    refine ⟨z * m q, ?_⟩
    exact_mod_cast he
  · rintro ⟨e, rfl⟩
    refine ⟨[q, 1], fun x => if x = q then e else 3 * e, ?_⟩
    intro r
    simp only [powerSum, if_true, if_neg (Ne.symm h1), one_pow, Int.cast_mul,
      Int.cast_ofNat]
    ring
