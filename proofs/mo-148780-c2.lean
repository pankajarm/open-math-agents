import OMAStatements.S_mo_148780_c2
import Mathlib

namespace W3fMo148780

theorem fourth (t : ℤ) : (t % 2 = 0 → t ^ 4 % 16 = 0) ∧ (t % 2 = 1 → t ^ 4 % 16 = 1) := by
  have h : t % 16 = 0 ∨ t % 16 = 1 ∨ t % 16 = 2 ∨ t % 16 = 3 ∨ t % 16 = 4 ∨ t % 16 = 5 ∨
      t % 16 = 6 ∨ t % 16 = 7 ∨ t % 16 = 8 ∨ t % 16 = 9 ∨ t % 16 = 10 ∨ t % 16 = 11 ∨
      t % 16 = 12 ∨ t % 16 = 13 ∨ t % 16 = 14 ∨ t % 16 = 15 := by omega
  have e : t ^ 4 % 16 = (t % 16) ^ 4 % 16 := by
    have ht : t = 16 * (t / 16) + t % 16 := by omega
    generalize t / 16 = q at ht
    generalize t % 16 = r at ht
    subst ht
    have : (16 * q + r) ^ 4 = r ^ 4 + 16 * (4096 * q ^ 4 + 1024 * q ^ 3 * r + 96 * q ^ 2 * r ^ 2 + 4 * q * r ^ 3) := by ring
    rw [this, Int.add_mul_emod_self_left]
  have h2 : t % 2 = t % 16 % 2 := by omega
  rw [e, h2]
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem form (x y z : ℤ) :
    OMA.S_mo_148780_c2.f x y z = (x + y + z) ^ 4 - 4 * (x * z ^ 3) - z ^ 4 := by
  unfold OMA.S_mo_148780_c2.f; ring

end W3fMo148780

open W3fMo148780 in
theorem OMA.solution : type_of% @OMA.S_mo_148780_c2.main := by
  refine ⟨fun x y z => by unfold OMA.S_mo_148780_c2.f₁ OMA.S_mo_148780_c2.f; ring, fun n => ?_⟩
  constructor
  · rintro ⟨x, y, z, rfl⟩
    rw [form]
    have hA := fourth (x + y + z)
    rcases Int.even_or_odd' z with ⟨w, rfl | rfl⟩
    · have hB := (fourth (2 * w)).1 (by omega)
      have h1 : x * (2 * w) ^ 3 = 8 * (x * w ^ 3) := by ring
      rw [h1]
      have : (x + y + 2 * w) % 2 = 0 ∨ (x + y + 2 * w) % 2 = 1 := by omega
      rcases this with h | h
      · have := hA.1 h; omega
      · have := hA.2 h; omega
    · have hB := (fourth (2 * w + 1)).2 (by omega)
      have : (x + y + (2 * w + 1)) % 2 = 0 ∨ (x + y + (2 * w + 1)) % 2 = 1 := by omega
      rcases this with h | h
      · have := hA.1 h; omega
      · have := hA.2 h; omega
  · rintro (h | h | h)
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
      exact ⟨-m, m, 1, by rw [form]; ring⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 3 := ⟨n / 4, by omega⟩
      exact ⟨-m - 1, m, 1, by rw [form]; ring⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = 16 * m + 1 := ⟨n / 16, by omega⟩
      rcases Int.even_or_odd' m with ⟨t, rfl | rfl⟩
      · exact ⟨2 - t, t - 1, 2, by rw [form]; ring⟩
      · exact ⟨-t - 1, t, 2, by rw [form]; ring⟩
