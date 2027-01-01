import OMAStatements.S_mo_401358_c2
import Mathlib.Init

open OMA.S_mo_401358_c2

theorem OMA.solution : type_of% @OMA.S_mo_401358_c2.main := by
  intro V E s t n hn c d
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨fun v => p v / n, ?_⟩
    intro e
    have h := hp e
    change n * c e - n * d e = p (t e) - p (s e) at h
    rw [← Int.mul_sub] at h
    have he : p (t e) = n * (c e - d e) + p (s e) := by omega
    have hdiv := congrArg (fun a : Int => a / n) he
    change p (t e) / n = (n * (c e - d e) + p (s e)) / n at hdiv
    rw [Int.mul_add_ediv_left _ _ hn] at hdiv
    change c e - d e = p (t e) / n - p (s e) / n
    omega
  · rintro ⟨p, hp⟩
    refine ⟨fun v => n * p v, ?_⟩
    intro e
    change n * c e - n * d e = n * p (t e) - n * p (s e)
    rw [← Int.mul_sub, ← Int.mul_sub, hp e]
