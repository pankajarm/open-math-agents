import OMAReductions.R_oeis_a092938_R2

/-!
The finite window of OEIS A092938. A periodic sieve certifies the odd-prime mask,
and shifted copies give a smaller prime endpoint for every midpoint in the window.
The periodic mask construction adapts the certificate used for OEIS A309655.
-/

namespace PrimeEndpoint

private def bound : ℕ := 1000001

private def periodMask (d : ℕ) : ℕ := (2 ^ (d * (bound / d + 1)) - 1) / (2 ^ d - 1)

private def divisors : List ℕ :=
  ((List.range 707).map (fun k => 2 * k + 3)).filter fun d =>
    decide (d < 11 ∨ d % 3 ≠ 0 ∧ d % 5 ≠ 0 ∧ d % 7 ≠ 0)

private def periodOK (d : ℕ) : Bool :=
  decide (0 < d ∧ periodMask d % 2 ^ d = 1 ∧
    (periodMask d >>> d) % 2 ^ (bound - d) = periodMask d % 2 ^ (bound - d))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem periodChecks : divisors.all periodOK = true := by decide +kernel

/-- On the checked range, a multiple of the period is marked. -/
private theorem periodMarks {d j : ℕ} (hd : d ∈ divisors) (hj : j < bound)
    (hm : d ∣ j) : (periodMask d).testBit j = true := by
  obtain ⟨hdpos, hlo, hshift⟩ : 0 < d ∧ periodMask d % 2 ^ d = 1 ∧
      (periodMask d >>> d) % 2 ^ (bound - d) = periodMask d % 2 ^ (bound - d) :=
    of_decide_eq_true (List.all_eq_true.mp periodChecks d hd)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hsmall : j < d
    · have jzero : j = 0 := by
        by_contra hne
        exact (Nat.not_le_of_gt hsmall) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hm)
      have h := congrArg (fun w : ℕ => w.testBit j) hlo
      simpa [jzero, hdpos] using h
    · have hdj : d ≤ j := by omega
      have hb : j - d < bound - d := by omega
      have h := congrArg (fun w : ℕ => w.testBit (j - d)) hshift
      simp only [Nat.testBit_mod_two_pow, hb, decide_true, Bool.true_and,
        Nat.testBit_shiftRight, Nat.add_sub_of_le hdj] at h
      rw [h]
      exact ih (j - d) (by omega) (by omega) (Nat.dvd_sub hm (dvd_refl d))

private def offset (d : ℕ) : ℕ := (3 * d - 1) / 2

private def compositeMask : List ℕ → ℕ
  | [] => 0
  | d :: ds => (periodMask d <<< offset d) ||| compositeMask ds

private theorem compositeMark {ds : List ℕ} {d j : ℕ} (hm : d ∈ ds)
    (hd : d ∈ divisors) (hj : j < bound) (hoff : offset d ≤ j)
    (hdiv : d ∣ j - offset d) : (compositeMask ds).testBit j = true := by
  induction ds with
  | nil => simp at hm
  | cons e es ih =>
    rw [compositeMask, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hm with h | h
    · left
      subst e
      rw [Nat.testBit_shiftLeft, decide_eq_true hoff, Bool.true_and]
      exact periodMarks hd (by omega) hdiv
    · exact Or.inr (ih h)

private def primeMask : ℕ := (2 ^ bound - 1) ^^^ (1 ||| compositeMask divisors)

theorem oddPrimeOfBit {j : ℕ} (hj : j < bound) (hbit : primeMask.testBit j = true) :
    (2 * j + 1).Prime := by
  simp only [primeMask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hj,
    decide_true, Nat.testBit_or] at hbit
  have hjpos : 0 < j := by
    by_contra! hz
    have hz' : j = 0 := by omega
    simp [hz'] at hbit
  by_contra hp
  let d := (2 * j + 1).minFac
  have hpD : d.Prime := Nat.minFac_prime (by omega)
  have hD := Nat.minFac_dvd (2 * j + 1)
  change d ∣ 2 * j + 1 at hD
  have hd2 := hpD.two_le
  have hdOdd : d % 2 = 1 := hpD.mod_two_eq_one_iff_ne_two.mpr (by
    intro he
    rw [he, Nat.dvd_iff_mod_eq_zero] at hD
    omega)
  have hd3 : 3 ≤ d := by omega
  have hsq : d ^ 2 ≤ 2 * j + 1 := Nat.minFac_sq_le_self (by omega) hp
  have hdBound : d ≤ 1415 := by
    by_contra! hn
    have hb := Nat.mul_self_le_mul_self (show 1416 ≤ d by omega)
    rw [pow_two] at hsq
    dsimp [bound] at hj
    omega
  have hdmem : d ∈ divisors := by
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · exact List.mem_map.mpr ⟨(d - 3) / 2, List.mem_range.mpr (by omega), by omega⟩
    · apply decide_eq_true
      by_cases hn : d < 11
      · exact Or.inl hn
      · have hmod (r : ℕ) (hr : 2 ≤ r) (hrd : r < d) : d % r ≠ 0 := by
          intro hz
          rcases hpD.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero hz) with ho | he <;> omega
        exact Or.inr ⟨hmod 3 (by decide) (by omega), hmod 5 (by decide) (by omega),
          hmod 7 (by decide) (by omega)⟩
  obtain ⟨m, hm⟩ := hD
  have hmOdd : m % 2 = 1 := by
    have he := congrArg (fun n : ℕ => n % 2) hm
    rw [Nat.mul_mod d m 2, hdOdd, Nat.one_mul, Nat.mod_mod] at he
    omega
  have hm3 : 3 ≤ m := by
    by_contra! hsmall
    have hm1 : m = 1 := by omega
    rw [hm1, Nat.mul_one] at hm
    rw [hm] at hsq
    have hlt := Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) (show 0 < d by omega)
    rw [Nat.one_mul, ← pow_two] at hlt
    omega
  let k := (m - 3) / 2
  have hmform : m = 3 + 2 * k := by dsimp [k]; omega
  have hshift : 2 * offset d + 1 = 3 * d := by dsimp [offset]; omega
  have hnform : 2 * j + 1 = 3 * d + 2 * (d * k) := by
    rw [hm, hmform]
    ring
  have hjform : j = offset d + d * k := by omega
  have bad := compositeMark hdmem hdmem hj (by omega) (by
    use k
    omega)
  simp [bad] at hbit



private def candidates : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
    83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
    173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
    263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
    359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
    457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
    569, 571, 577, 587, 593, 599, 601]

private theorem candidatePrime {p : ℕ} (hp : p ∈ candidates) : p.Prime := by
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem candidateBounds : candidates.all (fun p => decide (2 < p ∧ p ≤ 601)) = true := by
  decide +kernel

private def shiftedMask (mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => (mask <<< ((p + 1) / 2)) ||| shiftedMask mask ps

private theorem shiftedWitness {mask q : ℕ} {ps : List ℕ}
    (h : (shiftedMask mask ps).testBit q = true) :
    ∃ p ∈ ps, (p + 1) / 2 ≤ q ∧ mask.testBit (q - (p + 1) / 2) = true := by
  induction ps with
  | nil => simp [shiftedMask] at h
  | cons p ps ih =>
    rw [shiftedMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨p', hp', hw⟩ := ih h
      exact ⟨p', List.mem_cons_of_mem p hp', hw⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem coverage :
    ((shiftedMask primeMask candidates >>> 602) % 2 ^ 999399) = 2 ^ 999399 - 1 := by
  decide +kernel

private theorem largeEndpoint {q : ℕ} (hlo : 602 ≤ q) (hhi : q ≤ 1000000) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ (2 * q - p).Prime := by
  have h := congrArg (fun n : ℕ => n.testBit (q - 602)) coverage
  have hsize : q - 602 < 999399 := by omega
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hsize,
    decide_true, Bool.true_and, Nat.add_sub_cancel' hlo] at h
  obtain ⟨p, hmem, hle, hbit⟩ := shiftedWitness h
  obtain ⟨hpTwo, hpBound⟩ : 2 < p ∧ p ≤ 601 :=
    of_decide_eq_true (List.all_eq_true.mp candidateBounds p hmem)
  have hpPrime := candidatePrime hmem
  have hpOdd := hpPrime.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hm : 2 * q - p = 2 * (q - (p + 1) / 2) + 1 := by omega
  refine ⟨p, hpPrime, by omega, ?_⟩
  rw [hm]
  exact oddPrimeOfBit (by dsimp [bound]; omega) hbit

private def smallMask : ℕ := primeMask % 2 ^ 602

private def smallWitnesses (q : ℕ) : Bool :=
  candidates.any fun p => decide (p < q) && smallMask.testBit (q - (p + 1) / 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem smallCoverage :
    ((List.range 598).map fun i => i + 4).all smallWitnesses = true := by decide +kernel

private theorem smallEndpoint {q : ℕ} (hlo : 3 < q) (hhi : q < 602) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ (2 * q - p).Prime := by
  have hmem : q ∈ (List.range 598).map (fun i => i + 4) :=
    List.mem_map.mpr ⟨q - 4, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨p, hp, hs⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp smallCoverage _ hmem : smallWitnesses q = true)
  rw [Bool.and_eq_true] at hs
  obtain ⟨hpq, hb⟩ := hs
  have hpq' : p < q := of_decide_eq_true hpq
  have hprime := candidatePrime hp
  have hbounds : 2 < p ∧ p ≤ 601 := of_decide_eq_true (List.all_eq_true.mp candidateBounds p hp)
  have hodd := hprime.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hj : q - (p + 1) / 2 < 602 := by omega
  have hb' : primeMask.testBit (q - (p + 1) / 2) = true := by
    simpa [smallMask, hj] using hb
  have hm : 2 * q - p = 2 * (q - (p + 1) / 2) + 1 := by omega
  refine ⟨p, hprime, hpq', ?_⟩
  rw [hm]
  exact oddPrimeOfBit (by dsimp [bound]; omega) hb' 

theorem finiteEndpoint {q : ℕ} (hlo : 3 < q) (hhi : q ≤ 1000000) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ (2 * q - p).Prime := by
  by_cases hq : 602 ≤ q
  · exact largeEndpoint hq hhi
  · exact smallEndpoint hlo (by omega)

end PrimeEndpoint

theorem OMA.solution : OMA.R_oeis_a092938_R2.H3 := by
  intro q _ hlow hhigh
  exact PrimeEndpoint.finiteEndpoint hlow hhigh
