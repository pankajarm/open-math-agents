import OMAStatements.S_arxiv_2306_15300_c2
import Mathlib

namespace Z4Hook
open OMA.S_arxiv_2306_15300_c2 Finset

variable {N : ℕ}

noncomputable def H (N k m : ℕ) : MvPolynomial (Fin N) ℚ :=
  ∑ A ∈ powersetCard m (univ : Finset (Fin N)), ∑ i ∈ univ \ A,
    MvPolynomial.X i ^ k * ∏ j ∈ A, MvPolynomial.X j

lemma swap {M : Type*} [AddCommMonoid M] (m : ℕ) (F : Fin N → Finset (Fin N) → M) :
    ∑ A ∈ powersetCard (m + 1) (univ : Finset (Fin N)), ∑ i ∈ A, F i (A.erase i) =
    ∑ A ∈ powersetCard m (univ : Finset (Fin N)), ∑ i ∈ univ \ A, F i A := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩) (fun x _ => ⟨insert x.2 x.1, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff, mem_univ, subset_univ, true_and] at h ⊢
    refine ⟨by rw [card_erase_of_mem h.2, h.1]; rfl, by simp⟩
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff, mem_univ, subset_univ, true_and] at h ⊢
    exact ⟨by rw [card_insert_of_notMem h.2, h.1], by simp⟩
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_sdiff, mem_univ, true_and] at h
    simp [erase_insert h.2]
  · rintro ⟨A, i⟩ h
    rfl

lemma pe (k m : ℕ) : MvPolynomial.psum (Fin N) ℚ k * MvPolynomial.esymm (Fin N) ℚ (m + 1) =
    H N k (m + 1) + H N (k + 1) m := by
  have h2 := swap (N := N) m (fun i A => (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ (k + 1) *
    ∏ j ∈ A, MvPolynomial.X j)
  rw [H, H, ← h2, ← Finset.sum_add_distrib, MvPolynomial.psum, MvPolynomial.esymm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_sdiff (subset_univ A)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase A _ hi]
  ring

lemma H1 (m : ℕ) : H N 1 m = ((m + 1 : ℕ) : MvPolynomial (Fin N) ℚ) *
    MvPolynomial.esymm (Fin N) ℚ (m + 1) := by
  rw [H, ← swap (N := N) m (fun i A => (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ 1 *
    ∏ j ∈ A, MvPolynomial.X j), MvPolynomial.esymm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [pow_one, Finset.mul_prod_erase A _ hi]),
    Finset.sum_const, (mem_powersetCard.1 hA).2, nsmul_eq_mul]

lemma H20 : H N 2 0 = MvPolynomial.psum (Fin N) ℚ 2 := by
  simp [H, MvPolynomial.psum]

lemma p1 : MvPolynomial.psum (Fin N) ℚ 1 = MvPolynomial.esymm (Fin N) ℚ 1 := by
  simp [MvPolynomial.psum]

lemma cnt (i : Fin N) (A : Finset (Fin N)) (hi : i ∉ A) (x : Fin N) :
    (Multiset.replicate 3 i + A.val).count x = if x = i then 3 else if x ∈ A then 1 else 0 := by
  rw [Multiset.count_add, Multiset.count_replicate]
  by_cases h : x = i
  · subst h
    simp [Multiset.count_eq_zero_of_notMem (show x ∉ A.val from hi)]
  · have h' : ¬ i = x := fun e => h e.symm
    simp only [h, h', if_false, zero_add]
    rw [Multiset.count_eq_of_nodup A.nodup]
    simp

lemma shape (m : ℕ) (i : Fin N) (A : Finset (Fin N)) (hi : i ∉ A) (hA : A.card = m) :
    (Multiset.replicate 3 i + A.val).dedup.map (Multiset.replicate 3 i + A.val).count =
      3 ::ₘ Multiset.replicate m 1 := by
  have hd : (Multiset.replicate 3 i + A.val).dedup = (insert i A).val := by
    have : (Multiset.replicate 3 i + A.val).toFinset = insert i A := by
      ext x
      simp
    rw [← this]; rfl
  rw [hd, Finset.insert_val_of_notMem hi, Multiset.map_cons, cnt i A hi, if_pos rfl]
  congr 1
  rw [Multiset.eq_replicate]
  refine ⟨by simpa using hA, ?_⟩
  intro b hb
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hb
  have hx' : x ∈ A := hx
  rw [cnt i A hi, if_neg (by rintro rfl; exact hi hx'), if_pos hx']

lemma shape_inv (m : ℕ) (a : Multiset (Fin N))
    (h : a.dedup.map a.count = 3 ::ₘ Multiset.replicate m 1) :
    ∃ i, ∃ A : Finset (Fin N), i ∉ A ∧ A.card = m ∧ Multiset.replicate 3 i + A.val = a := by
  have h3 : 3 ∈ a.dedup.map a.count := by rw [h]; simp
  obtain ⟨i, hi, hc⟩ := Multiset.mem_map.1 h3
  have hi' : i ∈ a.toFinset := by simpa using hi
  have he : a.dedup = i ::ₘ (a.toFinset.erase i).val := by
    rw [Finset.erase_val]
    exact (Multiset.cons_erase hi).symm
  rw [he, Multiset.map_cons, hc] at h
  have h' := (Multiset.cons_inj_right 3).1 h
  have hA : (a.toFinset.erase i).card = m := by
    have := congrArg Multiset.card h'
    rw [Multiset.card_map, Multiset.card_replicate] at this
    exact this
  refine ⟨i, a.toFinset.erase i, by simp, hA, ?_⟩
  ext x
  rw [cnt i _ (by simp)]
  by_cases hx : x = i
  · subst hx; simp [hc]
  · rw [if_neg hx]
    by_cases hxa : x ∈ a
    · have hm : x ∈ a.toFinset.erase i := by simp [hx, hxa]
      rw [if_pos hm]
      have : a.count x ∈ (a.toFinset.erase i).val.map a.count := Multiset.mem_map_of_mem _ hm
      rw [h'] at this
      exact (Multiset.eq_of_mem_replicate this).symm
    · rw [if_neg (by simp [hxa]), Multiset.count_eq_zero_of_notMem hxa]

lemma msymm_hook (m : ℕ) : MvPolynomial.msymm (Fin N) ℚ (hook m) = H N 3 m := by
  rw [MvPolynomial.msymm, H, Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x hx => ⟨⟨Multiset.replicate 3 x.2 + x.1.val, ?_⟩, ?_⟩) ?_ ?_ ?_ ?_
  · simp only [mem_sigma, mem_powersetCard, mem_sdiff, mem_univ, subset_univ, true_and] at hx
    simp [hx.1]
    try omega
  · simp only [mem_sigma, mem_powersetCard, mem_sdiff, mem_univ, subset_univ, true_and] at hx
    apply Nat.Partition.ext
    exact shape m x.2 x.1 hx.2 hx.1
  · intros; simp
  · rintro ⟨A, i⟩ h ⟨B, j⟩ h' e
    simp only [mem_sigma, mem_powersetCard, mem_sdiff, mem_univ, subset_univ, true_and] at h h'
    have e' : Multiset.replicate 3 i + A.val = Multiset.replicate 3 j + B.val :=
      congrArg (fun z => z.1.1) e
    have hij : i = j := by
      have := congrArg (Multiset.count i) e'
      rw [cnt i A h.2, cnt j B h'.2, if_pos rfl] at this
      by_contra hne
      rw [if_neg hne] at this
      split_ifs at this <;> omega
    subst hij
    have := Finset.val_injective (add_left_cancel e')
    subst this
    rfl
  · rintro ⟨⟨a, ha⟩, hs⟩ _
    obtain ⟨i, A, hi, hA, e⟩ := shape_inv m a (congrArg Nat.Partition.parts hs)
    refine ⟨⟨A, i⟩, by simp [hi, hA], ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact e
  · rintro ⟨A, i⟩ h
    simp
    ring

lemma hook_formula (m : ℕ) : MvPolynomial.msymm (Fin N) ℚ (hook m) =
    (MvPolynomial.esymm (Fin N) ℚ 1 ^ 2 - 2 * MvPolynomial.esymm (Fin N) ℚ 2) *
      MvPolynomial.esymm (Fin N) ℚ (m + 1) -
    (MvPolynomial.esymm (Fin N) ℚ 1 * MvPolynomial.esymm (Fin N) ℚ (m + 2) -
      ((m + 3 : ℕ) : MvPolynomial (Fin N) ℚ) * MvPolynomial.esymm (Fin N) ℚ (m + 3)) := by
  have a := pe (N := N) 2 m
  have b := pe (N := N) 1 (m + 1)
  have c := pe (N := N) 1 0
  have d := H1 (N := N) (m + 2)
  have e := H1 (N := N) 1
  rw [p1] at b c
  rw [H20] at c
  simp only [zero_add, Nat.reduceAdd] at c e
  rw [msymm_hook]
  push_cast at *
  linear_combination -a + b + d - MvPolynomial.esymm (Fin N) ℚ (m + 1) * (c + e)

noncomputable def E (N k : ℕ) : MvPolynomial.symmetricSubalgebra (Fin N) ℚ :=
  ⟨MvPolynomial.esymm (Fin N) ℚ k, MvPolynomial.esymm_isSymmetric (Fin N) ℚ k⟩

lemma spec_E (k : ℕ) (hk : k + 1 ≤ N) : spec N (E N (k + 1)) =
    Polynomial.C (1 / ((k + 1).factorial : ℚ)) * Polynomial.X ^ ((k + 1).choose 2) := by
  have := MvPolynomial.esymmAlgEquiv_symm_apply (σ := Fin N) (R := ℚ) (Fintype.card_fin N) ⟨k, hk⟩
  simp only [spec, AlgHom.comp_apply]
  erw [this]
  simp

lemma spec_hook (m : ℕ) (hN : m + 3 ≤ N) :
    spec N ⟨MvPolynomial.msymm (Fin N) ℚ (hook m), MvPolynomial.msymm_isSymmetric (Fin N) ℚ (hook m)⟩ =
    (1 - Polynomial.X) * (Polynomial.C (1 / ((m + 1).factorial : ℚ)) *
        Polynomial.X ^ ((m + 1).choose 2)) -
      (Polynomial.C (1 / ((m + 2).factorial : ℚ)) * Polynomial.X ^ ((m + 2).choose 2) -
      ((m + 3 : ℕ) : Polynomial ℚ) *
        (Polynomial.C (1 / ((m + 3).factorial : ℚ)) * Polynomial.X ^ ((m + 3).choose 2))) := by
  have h : (⟨MvPolynomial.msymm (Fin N) ℚ (hook m),
      MvPolynomial.msymm_isSymmetric (Fin N) ℚ (hook m)⟩ :
      MvPolynomial.symmetricSubalgebra (Fin N) ℚ) =
      (E N 1 ^ 2 - 2 * E N 2) * E N (m + 1) - (E N 1 * E N (m + 2) -
        ((m + 3 : ℕ) : MvPolynomial.symmetricSubalgebra (Fin N) ℚ) * E N (m + 3)) := by
    apply Subtype.ext
    refine (hook_formula m).trans ?_
    push_cast
    rfl
  rw [h]
  simp only [map_sub, map_mul, map_pow, map_natCast, map_ofNat]
  rw [spec_E 0 (by omega), spec_E 1 (by omega), spec_E m (by omega), spec_E (m + 1) (by omega),
    spec_E (m + 2) (by omega)]
  have h2 : (2 : Polynomial ℚ) * (Polynomial.C (1 / ((1 + 1).factorial : ℚ)) *
      Polynomial.X ^ ((1 + 1).choose 2)) = Polynomial.X := by
    rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← mul_assoc, ← Polynomial.C_mul]
    norm_num [Nat.factorial]
  rw [h2]
  simp

noncomputable def J (m : ℕ) : Polynomial ℤ :=
  Polynomial.C (m.factorial : ℤ) *
    ∑ j ∈ range (m + 2), ∑ i ∈ range (m + 1 + j), Polynomial.X ^ i

lemma J_coeff (m i : ℕ) : (J m).coeff i =
    ((m.factorial * min (m + 2) (2 * m + 2 - i) : ℕ) : ℤ) := by
  rw [J, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.sum_ite_eq, mem_range]
  rw [Finset.sum_boole]
  have : (range (m + 2)).filter (fun j => i < m + 1 + j) = Ico (i - m) (m + 2) := by
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]
  push_cast
  congr 2
  omega

lemma J_mul (m : ℕ) : (1 - Polynomial.X) ^ 2 * (J m).map (Int.castRingHom ℚ) =
    (m.factorial : Polynomial ℚ) * (((m + 2 : ℕ) : Polynomial ℚ) * (1 - Polynomial.X) -
      Polynomial.X ^ (m + 1) + Polynomial.X ^ (2 * m + 3)) := by
  have g : ∀ n : ℕ, (1 - Polynomial.X : Polynomial ℚ) * ∑ i ∈ range n, Polynomial.X ^ i =
      1 - Polynomial.X ^ n := fun n => mul_neg_geom_sum _ n
  have : (J m).map (Int.castRingHom ℚ) = (m.factorial : Polynomial ℚ) *
      ∑ j ∈ range (m + 2), ∑ i ∈ range (m + 1 + j), Polynomial.X ^ i := by
    simp [J, Polynomial.map_sum]
  rw [this]
  have k : (1 - Polynomial.X : Polynomial ℚ) * ∑ j ∈ range (m + 2), ∑ i ∈ range (m + 1 + j),
      Polynomial.X ^ i = ((m + 2 : ℕ) : Polynomial ℚ) - Polynomial.X ^ (m + 1) *
        ∑ j ∈ range (m + 2), Polynomial.X ^ j := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ => g (m + 1 + j)), Finset.sum_sub_distrib,
      Finset.mul_sum]
    simp [pow_add]
  have l := g (m + 2)
  linear_combination (m.factorial : Polynomial ℚ) * (1 - Polynomial.X) * k -
    (m.factorial : Polynomial ℚ) * Polynomial.X ^ (m + 1) * l

lemma nStat_hook (m : ℕ) : nStat (hook m) = (m + 1).choose 2 := by
  rw [nStat, Finset.sum_eq_single 1]
  · congr 1
    rw [Multiset.filter_eq_self.2]
    · simp [hook]
    · intro a ha; exact (hook m).parts_pos ha
  · intro i hi h1
    have hi' : 2 ≤ i := by rw [mem_Icc] at hi; omega
    apply Nat.choose_eq_zero_of_lt
    have : Multiset.filter (fun p => i ≤ p) (hook m).parts ≤ {3} := by
      simp only [hook]
      have h0 : Multiset.filter (fun p => i ≤ p) (Multiset.replicate m 1) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro a ha; have := Multiset.eq_of_mem_replicate ha; omega
      by_cases h : i ≤ 3
      · rw [Multiset.filter_cons_of_pos _ h, h0]; rfl
      · rw [Multiset.filter_cons_of_neg _ h, h0]; simp
    have := Multiset.card_le_card this
    simp only [Multiset.card_singleton] at this
    omega
  · intro h; simp at h

lemma multFact_hook (m : ℕ) : multFact (hook m) = m.factorial := by
  rw [multFact, Finset.prod_eq_single 1]
  · simp [hook]
  · intro i hi h1
    have : Multiset.count i (hook m).parts ≤ 1 := by
      simp only [hook, Multiset.count_cons, Multiset.count_replicate]
      split_ifs <;> omega
    interval_cases (Multiset.count i (hook m).parts) <;> rfl
  · intro h; simp at h

lemma J_isJ (m : ℕ) (hN : m + 3 ≤ N) : IsJ N (hook m) (J m) := by
  have hc : Multiset.card (hook m).parts = m + 1 := by simp [hook]
  rw [IsJ, spec_hook m hN, nStat_hook, multFact_hook, hc]
  have e1 : m + 3 - (m + 1) = 2 := by omega
  have e2 : m + 3 - 1 = m + 2 := by omega
  rw [e1, e2, mul_right_comm, J_mul]
  have c2 : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
    rw [Nat.choose_succ_succ' (m + 1) 1, Nat.choose_one_right]; ring
  have c3 : (m + 3).choose 2 = (m + 1).choose 2 + (2 * m + 3) := by
    rw [Nat.choose_succ_succ' (m + 2) 1, Nat.choose_one_right, c2]; ring
  rw [c2, c3, pow_add, pow_add]
  have f1 : Polynomial.C (((m + 2).factorial * m.factorial : ℕ) : ℚ) *
      Polynomial.C (1 / ((m + 1).factorial : ℚ)) =
      (m.factorial : Polynomial ℚ) * ((m + 2 : ℕ) : Polynomial ℚ) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul]
    congr 1
    have := Nat.cast_ne_zero (R := ℚ).2 (Nat.factorial_ne_zero (m + 1))
    rw [Nat.factorial_succ (m + 1)]
    push_cast
    field_simp
    try ring
  have f2 : Polynomial.C (((m + 2).factorial * m.factorial : ℕ) : ℚ) *
      Polynomial.C (1 / ((m + 2).factorial : ℚ)) = (m.factorial : Polynomial ℚ) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_eq_natCast]
    congr 1
    have := Nat.cast_ne_zero (R := ℚ).2 (Nat.factorial_ne_zero (m + 2))
    push_cast
    field_simp
  have f3 : Polynomial.C (((m + 2).factorial * m.factorial : ℕ) : ℚ) * (((m + 3 : ℕ) : Polynomial ℚ) *
      Polynomial.C (1 / ((m + 3).factorial : ℚ))) = (m.factorial : Polynomial ℚ) := by
    rw [← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 1
    have := Nat.cast_ne_zero (R := ℚ).2 (Nat.factorial_ne_zero (m + 2))
    have h3 : ((m + 3 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Nat.factorial_succ (m + 2)]
    push_cast at h3 ⊢
    field_simp
    try ring
  linear_combination (1 - Polynomial.X) * Polynomial.X ^ ((m + 1).choose 2) * f1 -
    Polynomial.X ^ ((m + 1).choose 2) * Polynomial.X ^ (m + 1) * f2 +
    Polynomial.X ^ ((m + 1).choose 2) * Polynomial.X ^ (2 * m + 3) * f3

lemma J_deg (m : ℕ) : (J m).natDegree = 2 * m + 1 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [J_coeff, show 2 * m + 2 - i = 0 by omega]; simp
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [J_coeff, show 2 * m + 2 - (2 * m + 1) = 1 by omega]
    have := Nat.factorial_ne_zero m
    simpa using this

end Z4Hook

open Z4Hook OMA.S_arxiv_2306_15300_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_15300_c2.main := by
  intro m
  refine ⟨J m, ?_, J_coeff m, J_deg m, ?_, ?_⟩
  · intro N hN J'
    constructor
    · intro h
      have h0 := J_isJ m hN
      unfold IsJ at h h0
      rw [h] at h0
      have hne : ((1 - Polynomial.X) ^ (m + 3 - Multiset.card (hook m).parts) *
          Polynomial.X ^ nStat (hook m) : Polynomial ℚ) ≠ 0 := by
        refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ Polynomial.X_ne_zero)
        intro h
        have := congrArg (Polynomial.eval 0) h
        simp at this
      exact Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int (mul_left_cancel₀ hne h0)
    · rintro rfl
      exact J_isJ m hN
  · intro i hi
    rw [J_deg] at hi
    rw [J_coeff]
    have h1 : 0 < min (m + 2) (2 * m + 2 - i) := by omega
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos m) h1
  · intro i
    rw [J_coeff, J_coeff, J_coeff]
    have h : min (m + 2) (2 * m + 2 - i) * min (m + 2) (2 * m + 2 - (i + 2)) ≤
        min (m + 2) (2 * m + 2 - (i + 1)) ^ 2 := by
      rcases Nat.lt_or_ge i m with h | h
      · rw [min_eq_left (by omega : m + 2 ≤ 2 * m + 2 - i),
          min_eq_left (by omega : m + 2 ≤ 2 * m + 2 - (i + 1)), sq]
        exact Nat.mul_le_mul_left _ (min_le_left _ _)
      · rw [min_eq_right (by omega : 2 * m + 2 - i ≤ m + 2),
          min_eq_right (by omega : 2 * m + 2 - (i + 1) ≤ m + 2),
          min_eq_right (by omega : 2 * m + 2 - (i + 2) ≤ m + 2)]
        rcases Nat.lt_or_ge (2 * m + 2) (i + 2) with h' | h'
        · rw [show 2 * m + 2 - (i + 2) = 0 by omega]; simp
        · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h'
          rw [show 2 * m + 2 - i = t + 2 by omega, show 2 * m + 2 - (i + 1) = t + 1 by omega,
            show 2 * m + 2 - (i + 2) = t by omega]
          nlinarith
    have := Nat.mul_le_mul_left (m.factorial ^ 2) h
    have h2 : (m.factorial * min (m + 2) (2 * m + 2 - i)) *
        (m.factorial * min (m + 2) (2 * m + 2 - (i + 2))) ≤
        (m.factorial * min (m + 2) (2 * m + 2 - (i + 1))) ^ 2 := by
      calc _ = m.factorial ^ 2 * (min (m + 2) (2 * m + 2 - i) * min (m + 2) (2 * m + 2 - (i + 2))) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    exact_mod_cast h2
