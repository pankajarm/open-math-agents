import OMAStatements.S_mo_118156
import Mathlib
-- Credit: @pankajarm

theorem OMA.eis_zmod2 : ∀ x y : ZMod 2, x ^ 2 - x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by
  decide

theorem OMA.eis_even_of_even (a b : ℤ) (h : 2 ∣ a ^ 2 - a * b + b ^ 2) : 2 ∣ a ∧ 2 ∣ b := by
  have h' : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
  push_cast at h'
  obtain ⟨ha, hb⟩ := OMA.eis_zmod2 _ _ h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hb⟩

theorem OMA.eis_descent : ∀ n : ℕ, ∀ a b c d : ℤ,
    a.natAbs + b.natAbs + c.natAbs + d.natAbs = n →
    a ^ 2 - a * b + b ^ 2 = 2 * (c ^ 2 - c * d + d ^ 2) →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c d hn h
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := OMA.eis_even_of_even a b ⟨_, h⟩
  have h2 : c ^ 2 - c * d + d ^ 2 = 2 * (a' ^ 2 - a' * b' + b' ^ 2) := by linarith
  obtain ⟨⟨c', rfl⟩, ⟨d', rfl⟩⟩ := OMA.eis_even_of_even c d ⟨_, h2⟩
  have h3 : a' ^ 2 - a' * b' + b' ^ 2 = 2 * (c' ^ 2 - c' * d' + d' ^ 2) := by linarith
  by_cases hz : n = 0
  · subst hz; omega
  · have hlt : a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs < n := by omega
    obtain ⟨e1, e2, e3, e4⟩ := ih _ hlt a' b' c' d' rfl h3
    subst e1 e2 e3 e4; simp

theorem OMA.solution : type_of% @OMA.S_mo_118156.main := by
  intro a b c d h
  exact OMA.eis_descent _ a b c d rfl h
