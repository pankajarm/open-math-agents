import OMAStatements.S_arxiv_1901_03555_c2
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Choose

open OMA.S_arxiv_1901_03555_c2

private theorem support {R : Type} [Ring R] [StarRing R]
    (reg : ∀ x : R, ∃ y, x*y*x = x)
    (proper : ∀ x : R, star x*x = 0 → x = 0) (x : R) :
    ∃ p : R, p*x = x ∧ star p = p ∧ ∃ z, p = x*z := by
  obtain ⟨y,hy⟩ := reg (star x*x)
  let z := y * star x
  let p := x*z
  have ort : star x * (p*x-x) = 0 := by
    rw [mul_sub, sub_eq_zero]
    dsimp [p,z]
    simpa only [mul_assoc] using hy
  have eq : p*x = x := by
    apply sub_eq_zero.mp
    apply proper
    have fac : p*x-x = x*(z*x-1) := by rw [mul_sub, mul_one, ← mul_assoc]
    rw [congrArg star fac, star_mul, mul_assoc, ort, mul_zero]
  have h : p * star p = star p := by
    have hs : star p = x*(star y*star x) := by
      dsimp [p,z]
      rw [star_mul, star_mul, star_star, mul_assoc]
    rw [hs, ← mul_assoc, eq]
  have h' := congrArg star h
  rw [star_mul, star_star, h] at h'
  exact ⟨p,eq,h',z,rfl⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03555_c2.main := by
  intro R _ _ reg proper forbid a b hab
  by_contra bad
  have aux : ∀ n : ℕ, ∃ p : R, p*b^n = b^n ∧ star p = p ∧ ∃ z, p = b^n*z :=
    fun n => support reg proper _
  choose p hp0 using aux
  have hp : ∀ n, p n*b^n = b^n := fun n => (hp0 n).1
  have hs : ∀ n, star (p n) = p n := fun n => (hp0 n).2.1
  have fac : ∀ n, ∃ z, p n = b^n*z := fun n => (hp0 n).2.2
  choose z hz using fac
  have absorb : ∀ i j : ℕ, i ≤ j → p i * p j = p j := by
    intro i j h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [hz (i+k), pow_add, ← mul_assoc, ← mul_assoc, hp]
  have back : ∀ i j : ℕ, i ≤ j → p j * p i = p j := by
    intro i j h
    simpa only [star_mul, hs] using congrArg star (absorb i j h)
  have can : ∀ n : ℕ, a^n*b^n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ a, pow_succ' b, mul_assoc, ← mul_assoc a b, hab, one_mul, ih]
  apply forbid
  refine ⟨fun n => p n - p (n+1), ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have he := hp n
      rw [sub_eq_zero.mp h, hz (n+1), pow_succ, mul_assoc, mul_assoc] at he
      have cc := congrArg (fun u => a^n*u) he
      rw [← mul_assoc, can, one_mul] at cc
      have h' : b * (z (n+1) * b^n) = 1 := cc
      have hh : a = z (n+1)*b^n := by
        calc
          a = a*(b*(z (n+1)*b^n)) := by rw [h', mul_one]
          _ = _ := by rw [← mul_assoc, hab, one_mul]
      apply bad
      rw [hh, h']
    · dsimp only
      rw [sub_mul, mul_sub, mul_sub, absorb n n le_rfl,
        absorb n (n+1) (by omega), back n (n+1) (by omega),
        absorb (n+1) (n+1) le_rfl, sub_self, sub_zero]
    · simp only [star_sub, hs]
  · intro i j h
    dsimp only
    rw [sub_mul, mul_sub, mul_sub, absorb i j (by omega),
      absorb i (j+1) (by omega), absorb (i+1) j h, absorb (i+1) (j+1) (by omega), sub_self]
