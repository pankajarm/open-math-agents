import OMAStatements.S_oeis_a061265_c2
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat

open OMA.S_oeis_a061265_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a061265_c2.main := by
  have law : ∀ p q : Nat, q.Prime → num p q = q.sqrt - p.sqrt := by
    intro p q hq
    have no : ∀ k : Nat, k^2 ≠ q := by
      intro k he
      have hd : k ∣ q := ⟨k, by rw [← he, Nat.pow_two]⟩
      have h2 := hq.two_le
      rcases hq.eq_one_or_self_of_dvd k hd with h | h
      · subst k
        omega
      · subst k
        have hlt : q^1 < q^2 := Nat.pow_lt_pow_right (by omega) (by decide)
        rw [Nat.pow_one] at hlt
        omega
    have eq : ((Finset.range (q+1)).filter fun k => p < k^2 ∧ k^2 < q)
        = Finset.Ioc p.sqrt q.sqrt := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc,
        Nat.sqrt_lt', Nat.le_sqrt']
      have hk := no k
      have hb := Nat.sqrt_le_self q
      have hl := (Nat.le_sqrt' (n := q) (m := k))
      omega
    unfold num
    rw [eq, Nat.card_Ioc]
  refine ⟨law, ?_⟩
  intro u h0 hp hi n
  induction n with
  | zero => simp [tally, h0, Nat.sqrt_two]
  | succ n ih =>
    simp only [tally]
    have le := Nat.sqrt_le_sqrt (Nat.le_of_lt (hi n))
    have eq := law (u n) _ (hp (n+1))
    split <;> omega
