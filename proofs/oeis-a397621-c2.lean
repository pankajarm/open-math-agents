import OMAStatements.S_oeis_a397621_c2
import Mathlib

/-! Proof of oeis-a397621-c2. Part (i) is the proof on upstream main (batch PR #201299 by
@andreafulcheri, after PRs #31373, #97478 and #169865), copied with renamed namespaces. Part (ii)
identifies the LFSRs of the binary digits of A001317(n) with the connection polynomials of (i),
and computes the carry definition of A080079 as 2^(floor(log2 n)+1) - n. -/

namespace A397621C2

open Polynomial OMA.S_oeis_a397621_c2

private noncomputable abbrev Base : (ZMod 2)[X] := 1 + X

private theorem base_degree (m : ℕ) : (Base ^ m).natDegree ≤ m := by
  have h : Base.natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  simpa using natDegree_pow_le_of_le m h

private theorem base_constant (m : ℕ) : (Base ^ m).coeff 0 = 1 := by
  change constantCoeff (Base ^ m) = 1
  rw [map_pow]
  simp [Base]

private theorem base_binary_power (k : ℕ) : Base ^ (2 ^ k) = 1 + X ^ (2 ^ k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [one_pow] using add_pow_char_pow (1 : (ZMod 2)[X]) X 2 k

theorem partI : ∀ n : ℕ, 0 < n →
    IsLeast {L : ℕ | RecurrenceOrder n L} (2^(n.log2+1)-n) := by
  intro n hn
  let M := 2 ^ n.log2
  have hM : M ≤ n := Nat.log2_self_le hn.ne'
  have hdouble : 2 ^ (n.log2 + 1) = 2 * M := pow_succ' 2 _
  have hupper : n < 2 * M := hdouble ▸ Nat.lt_log2_self
  rw [hdouble]
  refine ⟨?_, ?_⟩
  · refine ⟨Base ^ (2 * M - n), base_constant _, base_degree _, fun j hlo hhi => ?_⟩
    change (Base ^ (2 * M - n) * Base ^ n).coeff j = 0
    rw [← pow_add, Nat.sub_add_cancel hupper.le, ← hdouble, base_binary_power, hdouble]
    simp [coeff_one, coeff_X_pow, show j ≠ 0 by omega, show j ≠ 2 * M by omega]
  · rintro L ⟨Q, hQ, hdegree, hrec⟩
    by_contra! hsmall
    let F := Q * Base ^ (n - M)
    have hFdeg : F.natDegree < M := by
      have h := natDegree_mul_le.trans (Nat.add_le_add hdegree (base_degree (n - M)))
      change (Q * Base ^ (n - M)).natDegree < M
      omega
    have hF₀ : F.coeff 0 = 1 := by simp [F, hQ, base_constant]
    have hprod : Q * Base ^ n = F + X ^ M * F := by
      conv_lhs => rw [← Nat.add_sub_of_le hM, pow_add, base_binary_power n.log2]
      change Q * ((1 + X ^ M) * Base ^ (n - M)) = _
      dsimp [F]
      ring
    have hzero := hrec M (by omega) hM
    change (Q * Base ^ n).coeff M = 0 at hzero
    rw [hprod, coeff_add, coeff_eq_zero_of_natDegree_lt hFdeg] at hzero
    simp [coeff_X_pow_mul', hF₀] at hzero

/-! Part (ii), first half: the binary digits of A001317(n). -/

theorem ofDigits_range (f : ℕ → ℕ) : ∀ m : ℕ,
    Nat.ofDigits 2 ((List.range m).map f) = ∑ k ∈ Finset.range m, f k * 2 ^ k
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ofDigits_range f m,
      Finset.sum_range_succ]
    simp
    ring

theorem digits_A (n : ℕ) :
    Nat.digits 2 (A001317 n) = (List.range (n + 1)).map (fun k => n.choose k % 2) := by
  have h : A001317 n = Nat.ofDigits 2 ((List.range (n + 1)).map (fun k => n.choose k % 2)) := by
    rw [ofDigits_range]; rfl
  rw [h]
  apply Nat.digits_ofDigits 2 (by norm_num)
  · intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨k, -, rfl⟩ := hl
    exact Nat.mod_lt _ (by norm_num)
  · intro hne
    simp [List.getLast_map, List.getLast_range]

theorem bin_len (n : ℕ) : (bin (A001317 n)).length = n + 1 := by
  simp [bin, digits_A]

theorem bin_get (n j : ℕ) (hj : j ≤ n) :
    (((bin (A001317 n)).getD j 0 : ℕ) : ZMod 2) = ((1 + X : (ZMod 2)[X]) ^ n).coeff j := by
  rw [coeff_one_add_X_pow]
  have hlen : j < ((List.range (n + 1)).map (fun k => n.choose k % 2)).reverse.length := by
    simp; omega
  simp only [bin, digits_A, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
    Option.getD_some, List.getElem_reverse, List.getElem_map, List.getElem_range,
    List.length_map, List.length_range]
  rw [ZMod.natCast_mod]
  congr 1
  rw [← Nat.choose_symm hj]
  congr 1

/-! Polynomials with coefficients q 0, ..., q L. -/

noncomputable def poly (q : ℕ → ZMod 2) (L : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (L + 1), C (q i) * X ^ i

theorem poly_coeff (q : ℕ → ZMod 2) (L k : ℕ) :
    (poly q L).coeff k = if k < L + 1 then q k else 0 := by
  simp [poly, finsetSum_coeff]

theorem poly_deg (q : ℕ → ZMod 2) (L : ℕ) : (poly q L).natDegree ≤ L := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [poly_coeff, if_neg (by
    have : L < k := by exact_mod_cast hk
    omega)]

theorem poly_conv (q : ℕ → ZMod 2) (L j : ℕ) (R : (ZMod 2)[X]) (hj : L ≤ j) :
    (poly q L * R).coeff j = ∑ i ∈ Finset.range (L + 1), q i * R.coeff (j - i) := by
  simp only [poly, Finset.sum_mul, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]

theorem eq_poly (Q : (ZMod 2)[X]) (L : ℕ) (h : Q.natDegree ≤ L) : Q = poly Q.coeff L := by
  ext k
  rw [poly_coeff]
  split_ifs with hk
  · rfl
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem lfsr_iff (n L : ℕ) : IsLFSR (bin (A001317 n)) L ↔ RecurrenceOrder n L := by
  rw [IsLFSR, bin_len]
  constructor
  · rintro ⟨c, hc⟩
    let q : ℕ → ZMod 2 := fun i => if i = 0 then 1 else -c (i - 1)
    refine ⟨poly q L, ?_, poly_deg q L, fun j hlo hhi => ?_⟩
    · rw [poly_coeff]; simp [q]
    · rw [poly_conv q L j _ hlo, Finset.sum_range_succ']
      have h := hc j hlo (by omega)
      rw [bin_get n j hhi] at h
      have hs : ∀ i ∈ Finset.range L, c i * (((bin (A001317 n)).getD (j - 1 - i) 0 : ℕ) : ZMod 2)
          = c i * ((1 + X : (ZMod 2)[X]) ^ n).coeff (j - (i + 1)) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [bin_get n _ (by omega), show j - 1 - i = j - (i + 1) by omega]
      rw [Finset.sum_congr rfl hs] at h
      have hq : ∀ i ∈ Finset.range L, q (i + 1) * ((1 + X : (ZMod 2)[X]) ^ n).coeff (j - (i + 1))
          = -(c i * ((1 + X : (ZMod 2)[X]) ^ n).coeff (j - (i + 1))) := by
        intro i _
        simp [q]
      rw [Finset.sum_congr rfl hq, Finset.sum_neg_distrib]
      simp only [q, if_pos rfl, Nat.sub_zero, one_mul]
      rw [← h]
      ring
  · rintro ⟨Q, hQ, hdeg, hrec⟩
    refine ⟨fun i => -Q.coeff (i + 1), fun j hlo hlt => ?_⟩
    have hjn : j ≤ n := by omega
    have h := hrec j hlo hjn
    rw [eq_poly Q L hdeg, poly_conv _ L j _ hlo, Finset.sum_range_succ'] at h
    rw [bin_get n j hjn]
    have hs : ∀ i ∈ Finset.range L,
        -Q.coeff (i + 1) * (((bin (A001317 n)).getD (j - 1 - i) 0 : ℕ) : ZMod 2)
          = -(Q.coeff (i + 1) * ((1 + X : (ZMod 2)[X]) ^ n).coeff (j - (i + 1))) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [bin_get n _ (by omega), show j - 1 - i = j - (i + 1) by omega]
      ring
    rw [Finset.sum_congr rfl hs, Finset.sum_neg_distrib]
    rw [hQ, Nat.sub_zero, one_mul] at h
    linear_combination h

theorem a_eq (n : ℕ) (hn : 0 < n) : a (A001317 n) = 2 ^ (n.log2 + 1) - n := by
  have h : {L : ℕ | IsLFSR (bin (A001317 n)) L} = {L : ℕ | RecurrenceOrder n L} := by
    ext L; exact lfsr_iff n L
  rw [a, h]
  exact (partI n hn).csInf_eq

/-! Part (ii), second half: the carry definition of A080079. -/

/-- A carry out of bit i: the low i+1 bits of n and k add up to at least 2^(i+1). -/
def Cr (n k i : ℕ) : Prop := 2 ^ (i + 1) ≤ n % 2 ^ (i + 1) + k % 2 ^ (i + 1)

theorem carry_imp (n k i : ℕ) (hk : k ≤ n) (hc : Cr n k i) :
    i < n.log2 + 1 ∧ n % 2 ^ (i + 1) ≠ 0 := by
  unfold Cr at hc
  have hN : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have h1 : n % 2 ^ (i + 1) ≤ n := Nat.mod_le _ _
  have h2 : k % 2 ^ (i + 1) ≤ k := Nat.mod_le _ _
  have h3 : k % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ (by positivity)
  refine ⟨?_, ?_⟩
  · by_contra hi
    have : 2 ^ (n.log2 + 1 + 1) ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this
    omega
  · intro h0
    omega

/-- One more binary digit. -/
theorem dbit (x i : ℕ) : x % 2 ^ (i + 1) = x % 2 ^ i + 2 ^ i * (if x.testBit i then 1 else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have : x / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases h : x / 2 ^ i % 2 <;> simp

theorem bsum (n k i : ℕ) : n % 2 ^ (i + 1) + k % 2 ^ (i + 1) = (n % 2 ^ i + k % 2 ^ i) +
    2 ^ i * ((if n.testBit i then 1 else 0) + (if k.testBit i then 1 else 0)) := by
  rw [dbit n i, dbit k i]; ring

theorem chain_carry (n k j l : ℕ) (hc : CarryChain n k j l) (hl : 1 ≤ l) : Cr n k (j + l - 1) := by
  obtain ⟨hn, hk, hp⟩ := hc
  have key : ∀ m, m + 1 ≤ l → 2 ^ (j + m + 1) ≤ n % 2 ^ (j + m + 1) + k % 2 ^ (j + m + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.add_zero, bsum, hn, hk, pow_succ]
      simp
    | succ m ih =>
      intro hm
      have h := ih (by omega)
      have hd := hp (j + m + 1) (by omega) (by omega)
      rw [show j + (m + 1) + 1 = j + m + 1 + 1 by omega, bsum, pow_succ]
      cases hb1 : n.testBit (j + m + 1) <;> cases hb2 : k.testBit (j + m + 1) <;>
        simp_all <;> omega
  have := key (l - 1) (by omega)
  unfold Cr
  rwa [show j + l - 1 + 1 = j + (l - 1) + 1 by omega]

theorem up_closed (n i i' : ℕ) (h : n % 2 ^ (i + 1) ≠ 0) (hii : i ≤ i') : n % 2 ^ (i' + 1) ≠ 0 := by
  intro h0
  apply h
  apply Nat.mod_eq_zero_of_dvd
  exact (pow_dvd_pow 2 (by omega)).trans (Nat.dvd_of_mod_eq_zero h0)

/-- The low m bits of n and 2^L - n add up to 0 or 2^m. -/
theorem exact_sum (n m : ℕ) (_hn : 0 < n) (hm : m ≤ n.log2 + 1) :
    n % 2 ^ m + (2 ^ (n.log2 + 1) - n) % 2 ^ m = if n % 2 ^ m = 0 then 0 else 2 ^ m := by
  have hN : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  set P := 2 ^ m with hP
  have hPpos : 0 < P := by positivity
  have hdvd : P ∣ 2 ^ (n.log2 + 1) := pow_dvd_pow 2 hm
  have hsum : (n % P + (2 ^ (n.log2 + 1) - n) % P) % P = 0 := by
    rw [← Nat.add_mod, show n + (2 ^ (n.log2 + 1) - n) = 2 ^ (n.log2 + 1) by omega]
    exact Nat.mod_eq_zero_of_dvd hdvd
  have h1 : n % P < P := Nat.mod_lt _ hPpos
  have h2 : (2 ^ (n.log2 + 1) - n) % P < P := Nat.mod_lt _ hPpos
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hq2 : q < 2 := by
    by_contra h
    have : P * 2 ≤ P * q := Nat.mul_le_mul_left _ (by omega)
    omega
  split_ifs with h0
  · interval_cases q <;> omega
  · interval_cases q <;> omega

theorem lowbit_ex (n : ℕ) (hn : 0 < n) : ∃ i, n % 2 ^ (i + 1) ≠ 0 :=
  ⟨n.log2, by rw [Nat.mod_eq_of_lt Nat.lt_log2_self]; omega⟩

theorem bit_set (n j : ℕ) (h : n.testBit j = true) : n % 2 ^ (j + 1) ≠ 0 := by
  rw [dbit, h]
  have : 0 < 2 ^ j := by positivity
  simp

theorem k0_chain (n : ℕ) (hn : 0 < n) :
    CarryChain n (2 ^ (n.log2 + 1) - n) (Nat.find (lowbit_ex n hn))
      (n.log2 + 1 - Nat.find (lowbit_ex n hn)) := by
  set t := Nat.find (lowbit_ex n hn) with ht
  have htn : n % 2 ^ (t + 1) ≠ 0 := Nat.find_spec (lowbit_ex n hn)
  have htle : t ≤ n.log2 :=
    Nat.find_min' (lowbit_ex n hn) (by rw [Nat.mod_eq_of_lt Nat.lt_log2_self]; omega)
  have hlow : n % 2 ^ t = 0 := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0, pow_zero]; exact Nat.mod_one n
    · have := Nat.find_min (lowbit_ex n hn) (show t - 1 < t by omega)
      push Not at this
      rwa [show t - 1 + 1 = t by omega] at this
  set k0 := 2 ^ (n.log2 + 1) - n
  have e1 := exact_sum n (t + 1) hn (by omega)
  have e0 := exact_sum n t hn (by omega)
  rw [if_neg htn] at e1
  rw [if_pos hlow] at e0
  have hb := bsum n k0 t
  rw [e1, e0, pow_succ] at hb
  have hpos : 0 < 2 ^ t := by positivity
  refine ⟨?_, ?_, ?_⟩
  · cases h1 : n.testBit t <;> cases h2 : k0.testBit t <;> simp [h1, h2] at hb ⊢
  · cases h1 : n.testBit t <;> cases h2 : k0.testBit t <;> simp [h1, h2] at hb ⊢
  · intro i h1 h2
    have hi1 := exact_sum n (i + 1) hn (by omega)
    have hi0 := exact_sum n i hn (by omega)
    rw [if_neg (up_closed n t i htn (by omega))] at hi1
    rw [if_neg (by
      have := up_closed n t (i - 1) htn (by omega)
      rwa [show i - 1 + 1 = i by omega] at this)] at hi0
    have hb' := bsum n k0 i
    rw [hi1, hi0, pow_succ] at hb'
    have : 0 < 2 ^ i := by positivity
    cases hx : n.testBit i <;> cases hy : k0.testBit i <;> simp [hx, hy] at hb' ⊢

/-- Every carry sequence of n + k with k ≤ n starts at or above the lowest set bit of n and
ends below bit log2 n + 1. -/
theorem chain_bound (n k j l : ℕ) (hn : 0 < n) (hk : k ≤ n) (hc : CarryChain n k j l) (hl : 1 ≤ l) :
    Nat.find (lowbit_ex n hn) ≤ j ∧ j + l - 1 < n.log2 + 1 ∧ Cr n k (j + l - 1) := by
  have hcr := chain_carry n k j l hc hl
  exact ⟨Nat.find_min' _ (bit_set n j hc.1), (carry_imp n k _ hk hcr).1, hcr⟩

theorem lc_le (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    longestCarry n k ≤ longestCarry n (2 ^ (n.log2 + 1) - n) := by
  have hN : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hM : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn.ne'
  have hd : 2 ^ (n.log2 + 1) = 2 * 2 ^ n.log2 := pow_succ' 2 _
  set t := Nat.find (lowbit_ex n hn) with ht
  have hub : ∀ k', k' ≤ n → ∀ l ∈ {l : ℕ | ∃ j : ℕ, CarryChain n k' j l}, l ≤ n.log2 + 1 - t := by
    rintro k' hk' l ⟨j, hj⟩
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · omega
    · have := chain_bound n k' j l hn hk' hj hpos
      omega
  have h0 : n.log2 + 1 - t ≤ longestCarry n (2 ^ (n.log2 + 1) - n) :=
    le_csSup ⟨_, hub _ (by omega)⟩ ⟨t, k0_chain n hn⟩
  exact (csSup_le' (hub k hk)).trans h0

theorem lc_lt (n k : ℕ) (hn : 0 < n) (hk : n + k < 2 ^ (n.log2 + 1)) :
    longestCarry n k < longestCarry n (2 ^ (n.log2 + 1) - n) := by
  have hN : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hM : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn.ne'
  have hd : 2 ^ (n.log2 + 1) = 2 * 2 ^ n.log2 := pow_succ' 2 _
  have hkn : k ≤ n := by omega
  set t := Nat.find (lowbit_ex n hn) with ht
  have htle : t ≤ n.log2 :=
    Nat.find_min' (lowbit_ex n hn) (by rw [Nat.mod_eq_of_lt Nat.lt_log2_self]; omega)
  have htop : ¬ Cr n k n.log2 := by
    unfold Cr
    rw [Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt (by omega)]
    omega
  have hub0 : ∀ l ∈ {l : ℕ | ∃ j : ℕ, CarryChain n (2 ^ (n.log2 + 1) - n) j l},
      l ≤ n.log2 + 1 - t := by
    rintro l ⟨j, hj⟩
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · omega
    · have := chain_bound n _ j l hn (by omega) hj hpos
      omega
  have hub : ∀ l ∈ {l : ℕ | ∃ j : ℕ, CarryChain n k j l}, l ≤ n.log2 - t := by
    rintro l ⟨j, hj⟩
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · omega
    · obtain ⟨h1, h2, h3⟩ := chain_bound n k j l hn hkn hj hpos
      have : j + l - 1 ≠ n.log2 := fun e => htop (e ▸ h3)
      omega
  have h0 : n.log2 + 1 - t ≤ longestCarry n (2 ^ (n.log2 + 1) - n) :=
    le_csSup ⟨_, hub0⟩ ⟨t, k0_chain n hn⟩
  have h1 : longestCarry n k ≤ n.log2 - t := csSup_le' hub
  omega

theorem A080079_eq (n : ℕ) (hn : 0 < n) : A080079 n = 2 ^ (n.log2 + 1) - n := by
  have hN : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hM : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn.ne'
  have hd : 2 ^ (n.log2 + 1) = 2 * 2 ^ n.log2 := pow_succ' 2 _
  apply IsLeast.csInf_eq
  refine ⟨⟨by omega, by omega, fun k' _ hk' => lc_le n k' hn hk'⟩, ?_⟩
  rintro k ⟨hk1, hkn, hmax⟩
  by_contra hlt
  push Not at hlt
  have h1 := lc_lt n k hn (by omega)
  have h2 := hmax (2 ^ (n.log2 + 1) - n) (by omega) (by omega)
  omega

end A397621C2

open A397621C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a397621_c2.main :=
  ⟨partI, fun n hn => by rw [a_eq n hn, A080079_eq n hn]⟩
