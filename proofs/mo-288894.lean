import OMAStatements.S_mo_288894

open OMA.S_mo_288894

private lemma sum_digits_toFinset_le_bits (out : List ℕ) :
    ∑ a ∈ out.toFinset, digits a ≤ bits out := by
  induction out with
  | nil => simp [bits]
  | cons x xs ih =>
    simp only [List.toFinset_cons, bits, List.map_cons, List.sum_cons]
    by_cases hx : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hx]
      exact le_trans ih (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hx]
      exact Nat.add_le_add_left ih _

private lemma card_digits_le (k : ℕ) (S : Finset ℕ) :
    (S.filter fun a => digits a ≤ k).card ≤ 2 ^ k := by
  have hsub : (S.filter fun a => digits a ≤ k) ⊆ Finset.range (2 ^ k) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_range]
    dsimp only [digits] at ha
    by_cases ha0 : a = 0
    · subst ha0
      exact Nat.two_pow_pos k
    · have hlog : Nat.log 2 a < k := by omega
      exact (Nat.log_lt_iff_lt_pow (by omega) ha0).mp hlog
  exact le_trans (Finset.card_le_card hsub) (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_288894.main := by
  intro rate hrate
  rintro ⟨C, D, B, N, hmain⟩
  let k : ℕ := 2 * C * D * B + 2
  obtain ⟨n, hn, hbig⟩ := hrate (D * B * 2 ^ (k + 1)) N
  obtain ⟨out, hbits, hlen, hpr⟩ := hmain n hn
  let S : Finset ℕ := primes out
  have hS_sub : S ⊆ out.toFinset := Finset.filter_subset _ _
  have hsum_le : ∑ a ∈ S, digits a ≤ bits out :=
    le_trans (Finset.sum_le_sum_of_subset hS_sub) (sum_digits_toFinset_le_bits out)
  let Ssmall : Finset ℕ := S.filter fun a => digits a ≤ k
  let Sbig : Finset ℕ := S.filter fun a => ¬ digits a ≤ k
  have hsplit : Ssmall.card + Sbig.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun a => digits a ≤ k)
  have hsmall_le : Ssmall.card ≤ 2 ^ k := card_digits_le k S
  have hbig_sum : (k + 1) * Sbig.card ≤ ∑ a ∈ S, digits a := by
    have h1 : ∑ a ∈ Sbig, (k + 1) ≤ ∑ a ∈ Sbig, digits a := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [Finset.mem_filter] at ha
      omega
    have h2 : ∑ a ∈ Sbig, digits a ≤ ∑ a ∈ S, digits a :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h1
    exact le_trans h1 h2
  have hDB_pos : 0 < D * B := by
    by_contra h0
    have h0' : D * B = 0 := by omega
    have hr0 : rate n ≤ D * (B * S.card) := le_trans hlen (Nat.mul_le_mul_left D hpr)
    rw [← mul_assoc, h0', zero_mul] at hr0
    omega
  have hrate_le : rate n ≤ D * B * S.card := by
    have hr0 : rate n ≤ D * (B * S.card) := le_trans hlen (Nat.mul_le_mul_left D hpr)
    linarith
  have hS_gt : 2 ^ (k + 1) < S.card := by
    nlinarith
  have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ']
  have hSbig_ge : S.card ≤ 2 * Sbig.card := by omega
  have hbits_le : bits out ≤ C * (D * B * S.card) :=
    le_trans hbits (Nat.mul_le_mul_left C hrate_le)
  have hchain : (k + 1) * S.card ≤ 2 * (C * D * B) * S.card := by
    have h1 : (k + 1) * S.card ≤ (k + 1) * (2 * Sbig.card) :=
      Nat.mul_le_mul_left (k + 1) hSbig_ge
    have h2 : (k + 1) * Sbig.card ≤ C * D * B * S.card := by
      have := le_trans hbig_sum (le_trans hsum_le hbits_le)
      linarith
    linarith
  have hS_pos : 0 < S.card := lt_of_le_of_lt (Nat.zero_le _) hS_gt
  have hk_le : k + 1 ≤ 2 * (C * D * B) := Nat.le_of_mul_le_mul_right hchain hS_pos
  dsimp only [k] at hk_le
  linarith
