import OMAStatements.S_mo_401958_c2
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_401958_c2

theorem OMA.solution : type_of% @OMA.S_mo_401958_c2.main := by
  intro A _ R p hp up red x
  have cancel : ∀ a b : A, p * a = p * b → a = b := by
    obtain ⟨u,rfl⟩ := up
    intro a b h
    exact (u.inv_mul_cancel_left a).symm.trans
      ((congrArg (fun z => (↑u⁻¹ : A) * z) h).trans (u.inv_mul_cancel_left b))
  have test : ∀ k : ℕ, (∀ n : ℕ, p^k * x^(2^n : ℕ) ∈ R) → x ∈ R := by
    intro k
    induction k with
    | zero =>
      intro h
      simpa using h 0
    | succ k ih =>
      intro h
      apply ih
      intro n
      let t := x^(2^n : ℕ)
      have h' : p^(k+1) * t^2 ∈ R := by
        have z := h (n+1)
        rw [pow_succ (2:ℕ), pow_mul] at z
        exact z
      obtain ⟨z,hz,he⟩ := red _ (h n) ⟨p^k*(p^(k+1)*t^2),R.mul_mem (R.pow_mem hp _) h',
        by change (p^(k+1)*t)^2 = _; ring⟩
      have eq : p^k*t = z := by
        apply cancel
        rw [← he]
        change p*(p^k*t) = p^(k+1)*t
        ring
      change p^k*t ∈ R
      rwa [eq]
  have allp : x ∈ R → ∃ k : ℕ, ∀ n : ℕ, p^k * x^n ∈ R :=
    fun hx => ⟨0,fun n => R.mul_mem (R.pow_mem hp _) (R.pow_mem hx n)⟩
  refine ⟨⟨allp,?_⟩, ⟨?_,?_⟩⟩
  · rintro ⟨k,h⟩
    exact test k (fun n => h (2^n))
  · intro h
    obtain ⟨k,hk⟩ := allp h
    exact ⟨k,fun n => hk (2^n)⟩
  · rintro ⟨k,h⟩
    exact test k h
