import OMAStatements.S_mo_499544_c2
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_mo_499544_c2

theorem OMA.solution : type_of% @OMA.S_mo_499544_c2.main := by
  intro p T inst D
  constructor
  · intro z
    let lift (n : ℕ) (w : T n) : T (n + 1) :=
      Classical.choose (D.onto n w)
    let x : ∀ n, T n := Nat.rec (motive := T) z lift
    refine ⟨x, ?_, rfl⟩
    intro n
    exact Classical.choose_spec (D.onto n (x n))
  intro x hx
  constructor
  · intro h0
    have hz (n : ℕ) : D.red n (x n) = 0 := by
      induction n with
      | zero => rw [D.base, h0]
      | succ n ih => rw [D.step, hx n, ih]
    have lift (n : ℕ) := (D.exactAt n _).mp (hz (n + 1))
    let y (n : ℕ) := Classical.choose (lift n)
    have hy (n : ℕ) : D.i n (y n) = x (n + 1) :=
      Classical.choose_spec (lift n)
    have hp (n : ℕ) : p • y n = x n := by
      rw [← D.lower, hy, hx n]
    refine ⟨y, ?_, hp⟩
    intro n
    apply D.inj n
    rw [D.upper, hp, hy]
  · rintro ⟨y, _, hy⟩
    rw [← hy 0, D.killed]
