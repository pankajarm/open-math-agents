import OMAStatements.S_mo_503619_c2
import Mathlib

namespace SGBound

/-- A prime factor of a composite odd number `2n + 1` is at most a third of it. -/
private lemma third (n : ℕ) (hn : ¬ (2 * n + 1).Prime) (q : ℕ) (hq : q.Prime) (hd : q ∣ 2 * n + 1) :
    3 * q ≤ 2 * n + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hq2 := hq.two_le
  rcases k with _ | _ | _ | k
  · omega
  · simp only [zero_add, mul_one] at hk; exact absurd (hk ▸ hq) hn
  · omega
  · rw [hk]; nlinarith

end SGBound

open SGBound in
theorem OMA.solution : type_of% @OMA.S_mo_503619_c2.main := by
  intro n hn
  refine ⟨⟨fun ⟨q, hq, hd, hle⟩ => ?_, fun h => ⟨_, h, dvd_rfl, by omega⟩⟩, third n⟩
  by_contra hc
  have := third n hc q hq hd
  have h3 : n = 1 := by omega
  subst h3
  exact hc (by norm_num)
