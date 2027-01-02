import OMAStatements.S_oeis_a216440_c2
import Mathlib

-- Conjunct (i) and the lemmas `deck_inv`, `rev_iff` are reused from @Genbox's merged proof of
-- oeis-a216440 (PR #26986); its header follows unchanged.
-- Shortened from the upstream argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e365addd0889b331ab5b42500d85b3d84f65a8cb/proofs/oeis-a216440.lean

open OMA.S_oeis_a216440_c2

namespace A216440c2Proof

theorem deck_inv (k m j) (hj : j < 2 * k) :
    deck k m j < 2 * k ∧ (2 ^ m * (deck k m j + 1) : ZMod (2 * k + 1)) = j + 1 := by
  induction m generalizing j with
  | zero => simp [deck, hj]
  | succ m ih =>
    refine (ih _ (by grind [src])).imp_right fun b => ?_
    rw [deck, pow_succ', mul_assoc,b]
    have hz := ZMod.natCast_self (2*k+1)
    obtain ⟨u,rfl|rfl⟩ := Nat.even_or_odd' j <;> simp [src,Nat.mul_add_div]
    · push_cast at hz
      linear_combination hz
    · ring

theorem rev_iff (k m) : Reverses k m ↔ 2 * k + 1 ∣ 2 ^ m + 1 := by
  obtain rfl|hk := k.eq_zero_or_pos
  · simp [Reverses]
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have := (deck_inv k m 0 (by omega)).2
    rw [h _ (by omega), Nat.sub_zero,Nat.cast_sub (by omega)] at this
    have hz := ZMod.natCast_self (2*k+1)
    push_cast at *
    linear_combination 2 ^ m * hz - this
  · intro h j hj
    obtain ⟨a, b⟩ := deck_inv k m j hj
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) ((ZMod.natCast_eq_zero_iff (deck k m j + j + 2) (2*k+1)).1 (by
      push_cast at *
      linear_combination (↑(deck k m j) + 1) * h - b)) (by omega)
    omega

open Classical in
theorem parent_main : ∀ n : ℕ, 1 ≤ n → shuffles n = a n := by
  rintro (_ | k) h <;> simp_all [shuffles, a, rev_iff, Nat.mul_add]

/-- The order argument: if `a(n) ≠ 0` and `n ≥ 2`, the order of 2 modulo `2n-1` is `2 a(n)`. -/
theorem order_eq (n : ℕ) (hn : 2 ≤ n) (ha : a n ≠ 0) :
    orderOf (2 : ZMod (2 * n - 1)) = 2 * a n := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ (2 * n - 1) ∣ 2 ^ m + 1 := by
    by_contra h
    exact ha (by unfold a; rw [dif_neg h])
  have haf : a n = Nat.find hex := by unfold a; rw [dif_pos hex]
  generalize hq : 2 * n - 1 = q at hex ⊢
  haveI : Fact (2 < q) := ⟨by omega⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ m, 1 ≤ m → q ∣ 2 ^ m + 1 → Nat.find hex ≤ m :=
    fun m h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
  rw [haf]
  generalize hAdef : Nat.find hex = A at hspec hmin ⊢
  -- 2^A = -1 in ZMod q
  have hA : (2 : ZMod q) ^ A = -1 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ A + 1) q).2 hspec.2
    push_cast at this
    linear_combination this
  have hne : (-1 : ZMod q) ≠ 1 := ZMod.neg_one_ne_one
  set o := orderOf (2 : ZMod q)
  have h2A : (2 : ZMod q) ^ (2 * A) = 1 := by
    rw [mul_comm, pow_mul, hA]; norm_num
  have hdvd : o ∣ 2 * A := orderOf_dvd_of_pow_eq_one h2A
  have hndvd : ¬ o ∣ A := by
    intro h
    exact hne (hA ▸ orderOf_dvd_iff_pow_eq_one.1 h)
  obtain ⟨k, hk⟩ := hdvd
  have hkodd : ¬ 2 ∣ k := by
    rintro ⟨j, rfl⟩
    exact hndvd ⟨j, by linarith⟩
  have ho2 : 2 ∣ o := by
    have : 2 ∣ o * k := ⟨A, hk.symm⟩
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 this with h | h
    · exact h
    · exact absurd h hkodd
  obtain ⟨h, hh⟩ := ho2
  have hA' : A = h * k := by rw [hh] at hk; linarith
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  have hy2 : ((2 : ZMod q) ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hh]; exact pow_orderOf_eq_one _
  have hyh : (2 : ZMod q) ^ h = -1 := by
    have : (2 : ZMod q) ^ A = (2 : ZMod q) ^ h := by
      rw [hA', pow_mul, hj, pow_succ, pow_mul, hy2, one_pow, one_mul]
    rw [← this, hA]
  have hh1 : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0, pow_zero] at hyh; exact absurd hyh.symm hne
    · exact h0
  have hdq : q ∣ 2 ^ h + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hyh]; ring
  have hle : A ≤ h := hmin h hh1 hdq
  have hk1 : 1 ≤ k := by omega
  have : A = h := by
    have : h ≤ A := by rw [hA']; exact Nat.le_mul_of_pos_right h hk1
    omega
  rw [hh, this]

theorem part2 : ∀ n : ℕ, 2 ≤ n → a n ≠ 0 → shuffles n = A002326 (n - 1) / 2 := by
  intro n hn ha
  have hq : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
  rw [parent_main n (by omega), A002326, hq, order_eq n hn ha]
  omega

theorem a_two : a 2 = 1 := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ (2 * 2 - 1) ∣ 2 ^ m + 1 := ⟨1, le_rfl, by norm_num⟩
  simp only [a, dif_pos hex]
  rw [Nat.find_eq_iff]
  refine ⟨⟨le_rfl, by norm_num⟩, fun m hm => ?_⟩
  omega

theorem ord5 : orderOf (2 : ZMod 5) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm h0 => ?_⟩
  interval_cases m <;> decide

theorem part3 : ¬ (∀ n : ℕ, 2 ≤ n → a n ≠ 0 → shuffles n = A002326 n / 2) := by
  intro h
  have := h 2 le_rfl (by rw [a_two]; norm_num)
  have h5 : orderOf (2 : ZMod (2 * 2 + 1)) = 4 := ord5
  rw [parent_main 2 (by norm_num), a_two, A002326, h5] at this
  norm_num at this

end A216440c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a216440_c2.main :=
  ⟨A216440c2Proof.parent_main, A216440c2Proof.part2, A216440c2Proof.part3⟩
