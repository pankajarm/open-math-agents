import OMAStatements.S_mo_43580_c2
import Mathlib

namespace W3eBDH

open ArithmeticFunction

theorem diff_eq (N q a : ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q]), vonMangoldt n) -
        ∑ p ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≡ a [MOD q]), Real.log p =
      ∑ n ∈ ((Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q])).filter (fun n => ¬ n.Prime),
        vonMangoldt n := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun n => n.Prime), Finset.filter_filter]
  have : ∑ p ∈ (Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q] ∧ n.Prime), vonMangoldt p =
      ∑ p ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≡ a [MOD q]), Real.log p := by
    rw [Finset.filter_congr (fun n _ => (and_comm : n ≡ a [MOD q] ∧ n.Prime ↔ _))]
    apply Finset.sum_congr rfl
    intro p hp
    exact vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1
  rw [this]; ring

/-- Non-prime prime powers up to `N` come from a box of size `√N · log₂ N`. -/
theorem card_bound (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤ Nat.sqrt N * Nat.log 2 N := by
  have hsub : (Finset.Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆
      ((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 1 (Nat.log 2 N))).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hn1, hpp, hnp⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · exfalso; apply hnp; have : k = 1 := by omega
        subst this; simpa using hp
      · exact h
    have hN : p ^ k ≤ N := (Finset.mem_Icc.mp hn1).2
    have hp2 : p * p ≤ N := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ N := hN
    have h2k : 2 ^ k ≤ N := le_trans (Nat.pow_le_pow_left hp.two_le k) hN
    apply Finset.mem_image.mpr
    refine ⟨(p, k), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨hp.one_lt.le, Nat.le_sqrt.mpr hp2⟩, ⟨by omega, Nat.le_log_of_pow_le (by norm_num) h2k⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = Nat.sqrt N * Nat.log 2 N := by simp

theorem bound (N q a : ℕ) :
    ∑ n ∈ ((Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q])).filter (fun n => ¬ n.Prime),
        vonMangoldt n ≤ ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) * Real.log N := by
  set T := ((Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q])).filter (fun n => ¬ n.Prime)
  set S := (Finset.Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  have h1 : ∑ n ∈ T, vonMangoldt n = ∑ n ∈ T.filter (fun n => IsPrimePow n), vonMangoldt n := by
    exact (Finset.sum_filter_of_ne fun n _ h => vonMangoldt_ne_zero_iff.mp h).symm
  have hsub : T.filter (fun n => IsPrimePow n) ⊆ S := by
    intro n hn
    simp only [T, S, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1.1.1, hn.2, hn.1.2⟩
  have hlog : ∀ n ∈ T.filter (fun n => IsPrimePow n), vonMangoldt n ≤ Real.log N := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hn)).1).2
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hn)).1).1
    calc vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
      _ ≤ Real.log N := Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)
  have hlog0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rw [h1]
  calc ∑ n ∈ T.filter (fun n => IsPrimePow n), vonMangoldt n
      ≤ ∑ _n ∈ T.filter (fun n => IsPrimePow n), Real.log N := Finset.sum_le_sum hlog
    _ = ((T.filter (fun n => IsPrimePow n)).card : ℝ) * Real.log N := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card : ℝ) * Real.log N := by
        apply mul_le_mul_of_nonneg_right _ hlog0
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) * Real.log N := by
        apply mul_le_mul_of_nonneg_right _ hlog0
        exact_mod_cast card_bound N

end W3eBDH

theorem OMA.solution : type_of% @OMA.S_mo_43580_c2.main := by
  intro N q a
  rw [W3eBDH.diff_eq]
  exact ⟨Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg, W3eBDH.bound N q a⟩
