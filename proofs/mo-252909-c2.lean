import OMAStatements.S_mo_252909_c2
open OMA.S_mo_252909_c2 Equiv Equiv.Perm Quandles

variable {Q : Type} [Fintype Q] [DecidableEq Q]

private lemma moved (p : Perm Q) (n : ℕ) :
    (p ^ n).support.card + (p.cycleType.filter (· ∣ n)).sum = p.cycleType.sum := by
  induction p using cycle_induction_on with
  | base_one => simp
  | base_cycles p hp =>
    rw [hp.cycleType]
    by_cases h : p.support.card ∣ n
    · have e : p ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (hp.orderOf.symm ▸ h)
      simp [Multiset.filter_singleton, e, h]
    · rw [hp.support_pow_eq_iff.mpr (by rwa [hp.orderOf])]
      simp [Multiset.filter_singleton, h]
  | induction_disjoint p q hd _ hp hq =>
    rw [hd.commute.mul_pow, (hd.pow_disjoint_pow n n).card_support_mul, hd.cycleType_mul,
      Multiset.filter_add, Multiset.sum_add, Multiset.sum_add]
    omega

private lemma splitCount (m : Multiset ℕ) (n : ℕ) :
    (m.filter (· ∣ n)).sum = m.count n * n + (m.filter (fun d => d ≠ n ∧ d ∣ n)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    by_cases h : a = n
    · subst a
      simp [ih, add_mul, add_comm, add_assoc]
    · by_cases hd : a ∣ n <;> simp [h, Ne.symm h, hd, ih, add_left_comm]

variable [Quandle Q]

private lemma counted (x : Q) (n : ℕ) :
    tr x n + ((translation x) ^ n).support.card = Fintype.card Q := by
  rw [tr, Perm.card_fixedPoints, Perm.sum_cycleType, Nat.sub_add_cancel (Finset.card_le_univ _)]

private lemma fromCycles {x y : Q}
    (h : (translation x).cycleType = (translation y).cycleType)
    (n : ℕ) : tr x n = tr y n := by
  have hx := moved (translation x) n
  rw [h] at hx
  have hy := moved (translation y) n
  have cx := counted x n
  have := counted y n
  omega

private lemma recover {x y : Q}
    (h : ∀ n, 0 < n → n ≤ Fintype.card Q → tr x n = tr y n) :
    (translation x).cycleType = (translation y).cycleType := by
  let p : Perm Q := translation x
  let q : Perm Q := translation y
  change p.cycleType = q.cycleType
  have ht : p.support.card = q.support.card := by
    have hx := counted x 1
    have hy := counted y 1
    rw [pow_one] at hx hy
    have h1 := h 1 Nat.one_pos (Fintype.card_pos_iff.mpr ⟨x⟩)
    exact Nat.add_left_cancel ((congrArg (· + p.support.card) h1.symm).trans
      (hx.trans hy.symm))
  apply Multiset.ext'
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 0 < n ∧ n ≤ Fintype.card Q
    · have he : (p ^ n).support.card = (q ^ n).support.card :=
        Nat.add_left_cancel ((congrArg (· + (p ^ n).support.card) (h n hn.1 hn.2).symm).trans
          ((counted x n).trans (counted y n).symm))
      have hp := moved p n
      have hq := moved q n
      rw [splitCount, Perm.sum_cycleType, ht, he] at hp
      rw [splitCount, Perm.sum_cycleType] at hq
      have hf : (p.cycleType.filter (fun d => d ≠ n ∧ d ∣ n)) =
          (q.cycleType.filter (fun d => d ≠ n ∧ d ∣ n)) := by
        apply Multiset.ext'
        intro d
        rw [Multiset.count_filter, Multiset.count_filter]
        split
        · rename_i hd
          exact ih d (lt_of_le_of_ne (Nat.le_of_dvd hn.1 hd.2) hd.1)
        · rfl
      rw [hf] at hp
      exact Nat.eq_of_mul_eq_mul_right hn.1 (Nat.add_right_cancel
        (Nat.add_left_cancel (hp.trans hq.symm)))
    · have hz (r : Perm Q) : n ∉ r.cycleType := by
        intro hm
        exact hn ⟨lt_trans Nat.zero_lt_one (one_lt_of_mem_cycleType hm),
          (le_card_support_of_mem_cycleType hm).trans (Finset.card_le_univ _)⟩
      rw [Multiset.count_eq_zero_of_notMem (hz p), Multiset.count_eq_zero_of_notMem (hz q)]

private lemma sameSign {x y : Q}
    (h : (translation x).cycleType = (translation y).cycleType) :
    det x = det y := by
  unfold det
  rw [Matrix.det_permutation, Matrix.det_permutation, sign_of_cycleType, sign_of_cycleType, h]

theorem OMA.solution : type_of% @OMA.S_mo_252909_c2.main := by
  intro Q _ _ _ x y
  have hc : (translation (x ◃ y)).cycleType = (translation y).cycleType := by
    unfold translation
    rw [Rack.ad_conj, cycleType_conj]
  refine ⟨?_, ?_, ⟨recover, fun h n _ _ => fromCycles h n⟩, fun h => sameSign (recover h),
    fromCycles hc, sameSign hc⟩
  · intro n
    have hm (p : Perm Q) (m : ℕ) : p.permMatrix ℤ ^ m = (p ^ m).permMatrix ℤ := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ' p, Matrix.permMatrix_mul, ih]
    rw [hm, Matrix.trace_permutation, tr, Set.fintypeCard_eq_ncard]
  · simp [det]
