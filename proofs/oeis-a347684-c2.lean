import OMAStatements.S_oeis_a347684_c2

/-!
Proof outline. Let gcd(n, i) = 1 and let t < n be the inverse of i modulo n, with
i t = 1 + n s0. For k = j n + i put s = j t + s0. Then t is also the inverse of k
modulo n, and k - s (or 0 when s = 0) is the inverse of n modulo k. If 2t ≤ n the
reduced inverses are t and s, and T(n,k) = n s + k t; otherwise they are n - t and
k - s, and T(n,k) = 2 n k - n s - k t. Both are linear in j with slopes 2 n t and
2 n (n - t), which is the claim. If gcd(n, i) > 1 every term is 0.
-/

namespace OMA.P_oeis_a347684_c2

open OMA.S_oeis_a347684_c2

theorem invMod_eq {u v r : ℕ} (hr : r < v) (h : u * r % v = 1 % v) (hc : Nat.Coprime u v) :
    invMod u v = r := by
  unfold invMod
  have hex : ∃ x, (List.range v).find? (fun r => u * r % v == 1 % v) = some x := by
    cases hf : (List.range v).find? (fun r => u * r % v == 1 % v) with
    | some x => exact ⟨x, rfl⟩
    | none =>
      have h1 := List.find?_eq_none.mp hf r (List.mem_range.mpr hr)
      simp [h] at h1
  obtain ⟨x, hx⟩ := hex
  rw [hx, Option.getD_some]
  have hp := List.find?_some hx
  have hm := List.mem_range.mp (List.mem_of_find?_eq_some hx)
  have hp' : u * x % v = 1 % v := by simpa using hp
  have h2 : u * x ≡ u * r [MOD v] := hp'.trans h.symm
  have h3 : x ≡ r [MOD v] := Nat.ModEq.cancel_left_of_coprime hc.symm h2
  exact h3.eq_of_lt_of_lt hm hr

theorem aux1 (a b s0 i : ℕ) (h : 2 * a ≤ b) (h2 : 2 * s0 < i) :
    b + i < 2 * (b + i - (a + s0)) := by omega

theorem aux2 (a b s0 i : ℕ) (h : b ≤ 2 * a) (h2 : i ≤ 2 * s0) :
    ¬ (b + i < 2 * (b + i - (a + s0))) := by omega

/-- The value of f(n, j n + i) in terms of the inverse t of i modulo n. -/
theorem core (n i j t s0 : ℕ) (hn : 2 ≤ n) (hi : 1 ≤ i) (ht : t < n)
    (hit : i * t = 1 + n * s0) :
    (2 * t ≤ n → f n (j * n + i) = n * (j * t + s0) + (j * n + i) * t) ∧
    (n < 2 * t → f n (j * n + i) + n * (j * t + s0) + (j * n + i) * t
      = 2 * n * (j * n + i)) := by
  have hs0 : s0 < i := by
    have h1 : i * t < i * n := Nat.mul_lt_mul_of_pos_left ht (by omega)
    have h2 : n * s0 < n * i := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left h2
  have hjt : j * t ≤ j * n := Nat.mul_le_mul_left j (by omega)
  have hsk : j * t + s0 < j * n + i := by omega
  -- t is the inverse of k modulo n
  have e1 : (j * n + i) * t = n * (j * t + s0) + 1 := by
    have : (j * n + i) * t = n * (j * t) + i * t := by ring
    rw [this, hit]; ring
  have m1 : (j * n + i) * t % n = 1 % n := by
    rw [e1, Nat.add_comm, Nat.add_mul_mod_self_left]
  have c1 : Nat.Coprime (j * n + i) n := Nat.coprime_of_mul_modEq_one t m1
  have inv1 : invMod (j * n + i) n = t := invMod_eq ht m1 c1
  have c2 : Nat.Coprime n (j * n + i) := c1.symm
  have hf : f n (j * n + i)
      = n * redInv n (j * n + i) + (j * n + i) * redInv (j * n + i) n := by
    unfold f
    rw [if_pos c2]
  -- the inverse of n modulo k
  have inv2 : invMod n (j * n + i) = if j * t + s0 = 0 then 0 else j * n + i - (j * t + s0) := by
    by_cases hs : j * t + s0 = 0
    · rw [if_pos hs]
      have hs0' : s0 = 0 := by omega
      have hit' : i * t = 1 := by rw [hit, hs0']; ring
      have hi1 : i = 1 := Nat.eq_one_of_mul_eq_one_right hit'
      have ht1 : t = 1 := by rw [hi1] at hit'; omega
      have hj : j = 0 := by
        rw [ht1, hs0'] at hs
        omega
      rw [hj, hi1]
      exact invMod_eq (by norm_num) (by simp) (by simp)
    · rw [if_neg hs]
      have e2 : n * (j * n + i - (j * t + s0)) = (j * n + i) * (n - t) + 1 := by
        obtain ⟨d, hd⟩ : ∃ d, j * n + i = j * t + s0 + d := ⟨j * n + i - (j * t + s0), by omega⟩
        obtain ⟨e, he⟩ : ∃ e, n = t + e := ⟨n - t, by omega⟩
        have hd' : j * n + i - (j * t + s0) = d := by omega
        have he' : n - t = e := by omega
        rw [hd', he']
        have hdZ : (j : ℤ) * n + i = j * t + s0 + d := by exact_mod_cast hd
        have heZ : (n : ℤ) = t + e := by exact_mod_cast he
        have hitZ : (i : ℤ) * t = 1 + n * s0 := by exact_mod_cast hit
        have : (n : ℤ) * d = (j * n + i) * e + 1 := by
          have h4 : (d : ℤ) = j * n + i - j * t - s0 := by linarith
          have h5 : (e : ℤ) = n - t := by linarith
          rw [h4, h5]
          linear_combination hitZ
        exact_mod_cast this
      apply invMod_eq (by omega)
      · rw [e2, Nat.add_comm, Nat.add_mul_mod_self_left]
      · exact c2
  constructor
  · intro h2t
    have hi2 : 2 * s0 < i := by
      have h1 : i * (2 * t) ≤ i * n := Nat.mul_le_mul_left i h2t
      have h2 : n * (2 * s0) < n * i := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left h2
    have hj2 : j * (2 * t) ≤ j * n := Nat.mul_le_mul_left j h2t
    have r1 : redInv (j * n + i) n = t := by
      unfold redInv
      rw [inv1, if_neg (by omega)]
    have r2 : redInv n (j * n + i) = j * t + s0 := by
      unfold redInv
      rw [inv2]
      by_cases hs : j * t + s0 = 0
      · rw [if_pos hs, if_neg (by omega), hs]
      · have hj3 : 2 * (j * t) ≤ j * n := by linarith
        rw [if_neg hs, if_pos (aux1 _ _ _ _ hj3 hi2)]
        omega
    rw [hf, r1, r2]
  · intro h2t
    have hi2 : i ≤ 2 * s0 := by
      by_contra hc
      have h1 : i * (n + 1) ≤ i * (2 * t) := Nat.mul_le_mul_left i (by omega)
      have h2 : n * (2 * s0 + 1) ≤ n * i := Nat.mul_le_mul_left n (by omega)
      nlinarith
    have hj2 : j * n ≤ j * (2 * t) := Nat.mul_le_mul_left j (by omega)
    have hs : j * t + s0 ≠ 0 := by omega
    have r1 : redInv (j * n + i) n = n - t := by
      unfold redInv
      rw [inv1, if_pos h2t]
    have r2 : redInv n (j * n + i) = j * n + i - (j * t + s0) := by
      unfold redInv
      have hj3 : j * n ≤ 2 * (j * t) := by linarith
      rw [inv2, if_neg hs, if_neg (aux2 _ _ _ _ hj3 hi2)]
    rw [hf, r1, r2]
    obtain ⟨d, hd⟩ : ∃ d, j * n + i = j * t + s0 + d := ⟨j * n + i - (j * t + s0), by omega⟩
    obtain ⟨e, he⟩ : ∃ e, n = t + e := ⟨n - t, by omega⟩
    have hd' : j * n + i - (j * t + s0) = d := by omega
    have he' : n - t = e := by omega
    rw [hd', he']
    have hdZ : (j : ℤ) * n + i = j * t + s0 + d := by exact_mod_cast hd
    have heZ : (n : ℤ) = t + e := by exact_mod_cast he
    have : (n : ℤ) * d + (j * n + i) * e + n * (j * t + s0) + (j * n + i) * t
        = 2 * n * (j * n + i) := by
      have h4 : (d : ℤ) = j * n + i - j * t - s0 := by linarith
      have h5 : (e : ℤ) = n - t := by linarith
      rw [h4, h5]
      ring
    exact_mod_cast this

theorem f_zero (n k : ℕ) (h : Nat.gcd n k ≠ 1) : f n k = 0 := by
  unfold f
  rw [if_neg h]

theorem main' : ∀ n j i : ℕ, 2 ≤ n → 1 ≤ i → i ≤ n →
    (A347684 n (j * n + i) : ℤ) = A347683 n i + 2 * n * j * A347687 n i := by
  intro n j i hn hi hin
  unfold A347684 A347683 A347687 A347684
  by_cases hg : Nat.gcd n i = 1
  · have hi' : i < n := by
      rcases Nat.lt_or_ge i n with h | h
      · exact h
      · have : i = n := by omega
        rw [this, Nat.gcd_self] at hg
        omega
    obtain ⟨t, ht, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime (Nat.Coprime.symm hg) (by omega : 1 < n)
    obtain ⟨s0, hit⟩ : ∃ s0, i * t = 1 + n * s0 := by
      refine ⟨i * t / n, ?_⟩
      have := Nat.div_add_mod (i * t) n
      omega
    have c := core n i j t s0 hn hi ht hit
    have c0 := core n i 0 t s0 hn hi ht hit
    have c1 := core n i 1 t s0 hn hi ht hit
    simp only [zero_mul, zero_add] at c0
    simp only [one_mul] at c1
    have hn0 : (2 * (n : ℤ)) ≠ 0 := by positivity
    rcases Nat.lt_or_ge n (2 * t) with h | h
    swap
    · have e := c.1 h
      have e0 := c0.1 h
      have e1 := c1.1 h
      have eZ : (f n (j * n + i) : ℤ) = n * (j * t + s0) + (j * n + i) * t := by exact_mod_cast e
      have e0Z : (f n i : ℤ) = n * s0 + i * t := by exact_mod_cast e0
      have e1Z : (f n (n + i) : ℤ) = n * (t + s0) + (n + i) * t := by exact_mod_cast e1
      have hd : (f n (n + i) : ℤ) - f n i = 2 * n * t := by rw [e1Z, e0Z]; ring
      rw [hd, Int.mul_ediv_cancel_left _ hn0, eZ, e0Z]
      ring
    · have e := c.2 h
      have e0 := c0.2 h
      have e1 := c1.2 h
      have eZ : (f n (j * n + i) : ℤ) + n * (j * t + s0) + (j * n + i) * t
          = 2 * n * (j * n + i) := by exact_mod_cast e
      have e0Z : (f n i : ℤ) + n * s0 + i * t = 2 * n * i := by exact_mod_cast e0
      have e1Z : (f n (n + i) : ℤ) + n * (t + s0) + (n + i) * t = 2 * n * (n + i) := by
        exact_mod_cast e1
      have hd : (f n (n + i) : ℤ) - f n i = 2 * n * (n - t) := by linear_combination e1Z - e0Z
      rw [hd, Int.mul_ediv_cancel_left _ hn0]
      linear_combination eZ - e0Z
  · have z1 : f n (j * n + i) = 0 := f_zero _ _ (by rw [Nat.gcd_mul_right_add_right]; exact hg)
    have z2 : f n i = 0 := f_zero _ _ hg
    have z3 : f n (n + i) = 0 := by
      apply f_zero
      have := Nat.gcd_mul_right_add_right n i 1
      rw [one_mul] at this
      rw [this]; exact hg
    rw [z1, z2, z3]
    simp

end OMA.P_oeis_a347684_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a347684_c2.main := OMA.P_oeis_a347684_c2.main'
