import OMAStatements.S_mo_509532_c2
import Mathlib.Data.Set.Finite.Basic

open OMA.S_mo_509532_c2

theorem OMA.solution : type_of% @OMA.S_mo_509532_c2.main := by
  intro programs
  classical
  let avoid (e b : ℕ) : ℕ :=
    if h : ∃ n, b < programs e n then programs e h.choose else b
  let a : ℕ → ℕ := Nat.rec 0 (fun e b => b + avoid e b + 1)
  have step (n : ℕ) : a (n+1) = a n + avoid n (a n) + 1 := rfl
  have strict : StrictMono a := strictMono_nat_of_lt_succ (fun n => by
    rw [step]
    omega)
  have large (b : ℕ) : ∃ x ∈ Set.range a, b < x := by
    refine ⟨a (b+1), ⟨b+1, rfl⟩, ?_⟩
    have bound (k : ℕ) : k ≤ a k := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have inc := step k
        omega
    exact bound (b+1)
  refine ⟨Set.range a, ?_, large, ?_⟩
  · intro m
    refine ⟨fun i => ⟨a i.val, ⟨i.val, rfl⟩⟩, ?_⟩
    intro i j eq
    exact Fin.ext (strict.injective (congrArg Subtype.val eq))
  · intro e inside
    have bounded (n : ℕ) : programs e n ≤ a e := by
      apply Nat.le_of_not_gt
      intro bad
      have ex : ∃ m, a e < programs e m := ⟨n, by omega⟩
      have lo := ex.choose_spec
      have hi : programs e ex.choose < a (e+1) := by
        rw [step, show avoid e (a e) = programs e ex.choose by simp [avoid, ex]]
        omega
      obtain ⟨i, hi'⟩ := inside ex.choose
      rcases Nat.lt_or_ge e i with h | h
      · have bound := strict.monotone (show e+1 ≤ i from h)
        omega
      · have bound := strict.monotone h
        omega
    refine ⟨⟨a e, bounded⟩, ?_, ?_⟩
    · intro inj
      let f : ℕ → Fin (a e + 1) := fun n => ⟨programs e n, Nat.lt_succ_of_le (bounded n)⟩
      exact not_injective_infinite_finite f (fun _ _ eq => inj (congrArg Fin.val eq))
    · obtain ⟨x, hx, lt⟩ := large (a e)
      exact ⟨x, hx, fun n => Nat.ne_of_lt (lt_of_le_of_lt (bounded n) lt)⟩
