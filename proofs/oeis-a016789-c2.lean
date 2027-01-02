import OMAStatements.S_oeis_a016789_c2
import Mathlib

/-! Proof of oeis-a016789-c2. Part (i) is the proof on upstream main (PR #104891 by @MMexicann,
shortening PR #9522 by @JamesSlash and PR #48051 by @andres-aguilar-dev), copied with renamed namespaces. Part (ii): the base -2 value of m satisfies
v(m) = m % 2 - 2 v(m / 2); this makes v injective and onto the integers, which gives the digit
recursions of r = v⁻¹, and an induction on j gives r(j) XOR r(-j) = j XOR 3j and
r(-j) XOR r(j+1) = j XOR (3j+1). -/

namespace OMA.S_oeis_a016789_c2.Proof

open OMA.S_oeis_a016789_c2

theorem part1 : ∀ y : ℕ, (∃ n : ℕ, a n = y) ↔ ∃ k : ℤ, (y : ℤ) ^ 3 = 3 * k + 2 := by
  intro y
  have h := (ZMod.intCast_eq_intCast_iff' ((y : ℤ) ^ 3) y 3).1 (by simp)
  simp only [a]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨(y : ℤ) ^ 3 / 3, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨y / 3, by omega⟩

theorem nv_rec (m : ℕ) : negaValue m = ((m % 2 : ℕ) : ℤ) + (-2) * negaValue (m / 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [negaValue, Nat.ofDigits]
  · unfold negaValue
    rw [Nat.digits_def' (by norm_num) hm]
    simp [Nat.ofDigits]

theorem nv_mod (m : ℕ) : negaValue m % 2 = ((m % 2 : ℕ) : ℤ) := by
  rw [nv_rec m]; omega

theorem nv_inj : ∀ s : ℕ, ∀ x y : ℕ, x + y ≤ s → negaValue x = negaValue y → x = y := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro x y hs hxy
    have hm : x % 2 = y % 2 := by
      have h1 := nv_mod x; have h2 := nv_mod y; rw [hxy] at h1; omega
    rcases Nat.eq_zero_or_pos (x + y) with h0 | hpos
    · omega
    · have hh : negaValue (x / 2) = negaValue (y / 2) := by
        have h1 := nv_rec x; have h2 := nv_rec y; rw [hm] at h1; rw [hxy] at h1; linarith
      have := ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) le_rfl hh
      omega

theorem nv_two_mul_add (b m : ℕ) (hb : b < 2) :
    negaValue (2 * m + b) = (b : ℤ) + (-2) * negaValue m := by
  rw [nv_rec]
  have h1 : (2 * m + b) % 2 = b := by omega
  have h2 : (2 * m + b) / 2 = m := by omega
  rw [h1, h2]

theorem nv_surj : ∀ s : ℕ, ∀ z : ℤ, z.natAbs ≤ s → ∃ m, negaValue m = z := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro z hz
    by_cases h0 : z = 0
    · exact ⟨0, by simp [negaValue, h0, Nat.ofDigits]⟩
    by_cases h1 : z = -1
    · refine ⟨3, ?_⟩
      have := nv_two_mul_add 1 1 (by norm_num)
      have h1' := nv_two_mul_add 1 0 (by norm_num)
      simp [negaValue, Nat.ofDigits, h1]
    · set b : ℕ := (z % 2).toNat with hbdef
      have hb : (b : ℤ) = z % 2 := by omega
      obtain ⟨m, hm⟩ := ih ((z - b) / (-2)).natAbs (by omega) ((z - b) / (-2)) le_rfl
      refine ⟨2 * m + b, ?_⟩
      rw [nv_two_mul_add b m (by omega), hm]
      omega

/-- The base -2 representation of z read in binary. -/
noncomputable def r (z : ℤ) : ℕ := sInf {m : ℕ | negaValue m = z}

theorem nv_r (z : ℤ) : negaValue (r z) = z := by
  obtain ⟨m, hm⟩ := nv_surj z.natAbs z le_rfl
  exact Nat.sInf_mem (s := {m : ℕ | negaValue m = z}) ⟨m, hm⟩

theorem r_eq (z : ℤ) (m : ℕ) (h : negaValue m = z) : r z = m :=
  nv_inj _ _ _ le_rfl (by rw [nv_r, h])

theorem r_even (j : ℕ) : r (2 * j) = 2 * r (-(j : ℤ)) :=
  r_eq _ _ (by rw [show 2 * r (-(j:ℤ)) = 2 * r (-(j:ℤ)) + 0 by rfl, nv_two_mul_add 0 _ (by norm_num), nv_r]; push_cast; ring)

theorem r_odd (j : ℕ) : r (2 * j + 1) = 2 * r (-(j : ℤ)) + 1 :=
  r_eq _ _ (by rw [nv_two_mul_add 1 _ (by norm_num), nv_r]; push_cast; ring)

theorem r_neven (j : ℕ) : r (-(2 * j : ℕ)) = 2 * r (j : ℤ) :=
  r_eq _ _ (by rw [show 2 * r (j:ℤ) = 2 * r (j:ℤ) + 0 by rfl, nv_two_mul_add 0 _ (by norm_num), nv_r]; push_cast; ring)

theorem r_nodd (j : ℕ) : r (-(2 * j + 1 : ℕ)) = 2 * r ((j + 1 : ℕ) : ℤ) + 1 :=
  r_eq _ _ (by rw [nv_two_mul_add 1 _ (by norm_num), nv_r]; push_cast; ring)

theorem xor_ee (x y : ℕ) : (2 * x) ^^^ (2 * y) = 2 * (x ^^^ y) := by
  have := Nat.xor_bit false x false y
  simpa [Nat.bit_false, Nat.bit_val] using this

theorem xor_oo (x y : ℕ) : (2 * x + 1) ^^^ (2 * y + 1) = 2 * (x ^^^ y) := by
  have := Nat.xor_bit true x true y
  simpa [Nat.bit_true, Nat.bit_val] using this

theorem xor_oe (x y : ℕ) : (2 * x + 1) ^^^ (2 * y) = 2 * (x ^^^ y) + 1 := by
  have := Nat.xor_bit true x false y
  simpa [Nat.bit_true, Nat.bit_false, Nat.bit_val] using this

theorem xor_eo (x y : ℕ) : (2 * x) ^^^ (2 * y + 1) = 2 * (x ^^^ y) + 1 := by
  have := Nat.xor_bit false x true y
  simpa [Nat.bit_true, Nat.bit_false, Nat.bit_val] using this

theorem xL : ∀ i : ℕ, (i + 1) ^^^ (3 * (i + 1)) = i ^^^ (3 * i + 2) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [show 3 * (2 * k + 1) = 2 * (3 * k + 1) + 1 by ring, xor_oo,
        show 3 * (2 * k) + 2 = 2 * (3 * k + 1) by ring, xor_ee]
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, show 3 * (2 * (k + 1)) = 2 * (3 * (k + 1)) by ring,
        xor_ee, ih k (by omega), show 3 * (2 * k + 1) + 2 = 2 * (3 * k + 2) + 1 by ring, xor_oo]

theorem key : ∀ j : ℕ,
    r (j : ℤ) ^^^ r (-(j : ℤ)) = j ^^^ (3 * j) ∧
    r (-(j : ℤ)) ^^^ r ((j + 1 : ℕ) : ℤ) = j ^^^ (3 * j + 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · have h0 : r 0 = 0 := r_eq 0 0 (by simp [negaValue, Nat.ofDigits])
        have h1 : r 1 = 1 := r_eq 1 1 (by simp [negaValue, Nat.ofDigits])
        simp [h0, h1]
      have IH := ih i (by omega)
      constructor
      · have e1 : r ((2 * i : ℕ) : ℤ) = 2 * r (-(i : ℤ)) := by
          have := r_even i; push_cast at this ⊢; exact this
        have e2 : r (-((2 * i : ℕ) : ℤ)) = 2 * r (i : ℤ) := r_neven i
        rw [e1, e2, xor_ee, Nat.xor_comm, IH.1, show 3 * (2 * i) = 2 * (3 * i) by ring, xor_ee]
      · have e2 : r (-((2 * i : ℕ) : ℤ)) = 2 * r (i : ℤ) := r_neven i
        have e3 : r (((2 * i + 1 : ℕ)) : ℤ) = 2 * r (-(i : ℤ)) + 1 := by
          have := r_odd i; push_cast at this ⊢; exact this
        rw [e2, e3, xor_eo, IH.1, show 3 * (2 * i) + 1 = 2 * (3 * i) + 1 by ring, xor_eo]
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · have h1 : r 1 = 1 := r_eq 1 1 (by simp [negaValue, Nat.ofDigits])
        have h3 : r (-1) = 3 := r_eq (-1) 3 (by norm_num [negaValue, Nat.ofDigits])
        have h6 : r 2 = 6 := r_eq 2 6 (by norm_num [negaValue, Nat.ofDigits])
        simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_one, Nat.reduceAdd, Nat.cast_ofNat, h1, h3, h6]
        decide
      have IH := ih i (by omega)
      have IH1 := ih (i + 1) (by omega)
      constructor
      · have e1 : r (((2 * i + 1 : ℕ)) : ℤ) = 2 * r (-(i : ℤ)) + 1 := by
          have := r_odd i; push_cast at this ⊢; exact this
        have e2 : r (-((2 * i + 1 : ℕ) : ℤ)) = 2 * r ((i + 1 : ℕ) : ℤ) + 1 := r_nodd i
        rw [e1, e2, xor_oo, IH.2, show 3 * (2 * i + 1) = 2 * (3 * i + 1) + 1 by ring, xor_oo]
      · have e2 : r (-((2 * i + 1 : ℕ) : ℤ)) = 2 * r ((i + 1 : ℕ) : ℤ) + 1 := r_nodd i
        have e3 : r (((2 * i + 1 + 1 : ℕ)) : ℤ) = 2 * r (-((i + 1 : ℕ) : ℤ)) := by
          have := r_even (i + 1); push_cast at this ⊢; rw [← this]; ring_nf
        rw [e2, e3, xor_oe, IH1.1, xL i, show 3 * (2 * i + 1) + 1 = 2 * (3 * i + 2) by ring, xor_oe]

theorem part2 : ∀ n : ℕ, a n = n ^^^ A005351 (n + 1) ^^^ A005352 (n + 1) := by
  intro n
  have h1 : A005351 (n + 1) = r ((n + 1 : ℕ) : ℤ) := rfl
  have h2 : A005352 (n + 1) = r (-((n + 1 : ℕ) : ℤ)) := rfl
  rw [Nat.xor_assoc, h1, h2, (key (n + 1)).1, xL n, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  simp [a]

end OMA.S_oeis_a016789_c2.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a016789_c2.main :=
  ⟨OMA.S_oeis_a016789_c2.Proof.part1, OMA.S_oeis_a016789_c2.Proof.part2⟩
