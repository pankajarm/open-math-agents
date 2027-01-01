import OMAStatements.S_arxiv_2209_12851_c2
import Mathlib

namespace WF04C

/-- An odd square is `1` modulo `8`. -/
theorem odd_sq_mod (a : ℤ) (ha : Odd a) : a ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  have e : (2 * k + 1) ^ 2 = 8 * m + 1 := by
    have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [this, hm]; ring
  rw [e]
  omega

/-- An odd integer whose square is at most `20` has square `1` or `9`. -/
theorem odd_small (a : ℤ) (ha : Odd a) (h : a ^ 2 ≤ 20) : a ^ 2 = 1 ∨ a ^ 2 = 9 := by
  have h1 : -4 ≤ a := by nlinarith
  have h2 : a ≤ 4 := by nlinarith
  obtain ⟨k, rfl⟩ := ha
  have : -2 ≤ k := by omega
  have : k ≤ 1 := by omega
  interval_cases k <;> norm_num

end WF04C

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_12851_c2.main := by
  intro a b c d ha hb hc hd
  unfold OMA.S_arxiv_2209_12851_c2.sq
  have ma := WF04C.odd_sq_mod a ha
  have mb := WF04C.odd_sq_mod b hb
  have mc := WF04C.odd_sq_mod c hc
  have md := WF04C.odd_sq_mod d hd
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    have pa := sq_nonneg a
    have pb := sq_nonneg b
    have pc := sq_nonneg c
    have pd := sq_nonneg d
    rcases WF04C.odd_small a ha (by linarith) with ea | ea <;>
    rcases WF04C.odd_small b hb (by linarith) with eb | eb <;>
    rcases WF04C.odd_small c hc (by linarith) with ec | ec <;>
    rcases WF04C.odd_small d hd (by linarith) with ed | ed <;>
    simp only [ea, eb, ec, ed] at h ⊢ <;> (try norm_num at h ⊢) <;> (try omega)
  · rintro ⟨hall, hcount⟩
    have ea := hall (a ^ 2) (by simp)
    have eb := hall (b ^ 2) (by simp)
    have ec := hall (c ^ 2) (by simp)
    have ed := hall (d ^ 2) (by simp)
    rcases ea with ea | ea <;> rcases eb with eb | eb <;>
    rcases ec with ec | ec <;> rcases ed with ed | ed <;>
    simp only [ea, eb, ec, ed] at hcount ⊢ <;> (try simp [List.count_cons] at hcount ⊢) <;> (try norm_num at hcount ⊢) <;> (try omega)
