import OMAStatements.S_mo_476732

noncomputable section

namespace OMA.S_mo_476732

open MeasureTheory

private lemma part1_proof :
    ∀ L : AddSubgroup Phase, lagrangian L → ∀ p : Phase,
      ¬∀ w ∈ L, 0 ≤ (p + w).2.2.1 ∧ 0 ≤ (p + w).2.2.2 := by
  intro L hL p hpos
  have hzero : ∀ w ∈ L, w.2.2.1 = 0 ∧ w.2.2.2 = 0 := by
    intro w hw
    have h1 : ∀ k : ℤ, 0 ≤ p.2.2.1 + (k : ℝ) * w.2.2.1 ∧ 0 ≤ p.2.2.2 + (k : ℝ) * w.2.2.2 := by
      intro k
      have hkw := hpos (k • w) (L.zsmul_mem hw k)
      simpa [zsmul_eq_mul] using hkw
    constructor
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨k, hk⟩ := exists_int_gt (-p.2.2.1 / w.2.2.1)
        have hmul : (k : ℝ) * w.2.2.1 < -p.2.2.1 := by
          have := mul_lt_mul_of_neg_right hk hlt
          rw [div_mul_cancel₀ _ hne] at this
          exact this
        linarith [(h1 k).1]
      · obtain ⟨k, hk⟩ := exists_int_lt (-p.2.2.1 / w.2.2.1)
        have hmul : (k : ℝ) * w.2.2.1 < -p.2.2.1 := by
          have := mul_lt_mul_of_pos_right hk hgt
          rw [div_mul_cancel₀ _ hne] at this
          exact this
        linarith [(h1 k).1]
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨k, hk⟩ := exists_int_gt (-p.2.2.2 / w.2.2.2)
        have hmul : (k : ℝ) * w.2.2.2 < -p.2.2.2 := by
          have := mul_lt_mul_of_neg_right hk hlt
          rw [div_mul_cancel₀ _ hne] at this
          exact this
        linarith [(h1 k).2]
      · obtain ⟨k, hk⟩ := exists_int_lt (-p.2.2.2 / w.2.2.2)
        have hmul : (k : ℝ) * w.2.2.2 < -p.2.2.2 := by
          have := mul_lt_mul_of_pos_right hk hgt
          rw [div_mul_cancel₀ _ hne] at this
          exact this
        linarith [(h1 k).2]
  let u : Phase := (0, 0, 1, 0)
  have huL : u ∈ L := (hL u).mp (by
    intro q hq
    obtain ⟨hq1, hq2⟩ := hzero q hq
    simp [omega, u, hq1, hq2])
  have hu1 := (hzero u huL).1
  norm_num [u] at hu1

private lemma part2_proof :
    ∀ a : ℝ, ∃ L : AddSubgroup Phase, lagrangian L ∧
      (∀ w, w ∈ L ↔ w.1 = 0 ∧ w.2.2.2 = a * w.2.2.1) ∧
      ∀ b : ℝ, (∀ w ∈ L, w.2.2.2 = b * w.2.2.1) ↔ b = a := by
  intro a
  let L : AddSubgroup Phase :=
    { carrier := {w : Phase | w.1 = 0 ∧ w.2.2.2 = a * w.2.2.1}
      zero_mem' := by simp
      add_mem' := by
        rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        refine ⟨by simp [hx1, hy1], ?_⟩
        simp only [Prod.snd_add, Prod.fst_add, hx2, hy2]
        ring
      neg_mem' := by
        rintro x ⟨hx1, hx2⟩
        refine ⟨by simp [hx1], ?_⟩
        simp only [Prod.snd_neg, Prod.fst_neg, hx2]
        ring }
  refine ⟨L, ?_, fun w => Iff.rfl, ?_⟩
  · intro p
    constructor
    · intro h
      have hp1 : p.1 = 0 := by
        have hq := h (0, 1, 0, 0) (by show (0 : UnitAddCircle) = 0 ∧ (0 : ℝ) = a * 0; simp)
        simpa [omega] using hq
      have hp2 : p.2.2.2 = a * p.2.2.1 := by
        by_contra hne
        let d : ℝ := a * p.2.2.1 - p.2.2.2
        have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        let x : ℝ := 1 / (2 * d)
        have hq := h (0, 0, x, a * x) (by show (0 : UnitAddCircle) = 0 ∧ a * x = a * x; exact ⟨rfl, rfl⟩)
        have hcalc : p.2.2.1 * (a * x) - p.2.2.2 * x = (1 / 2 : ℝ) := by
          have h1 : p.2.2.1 * (a * x) - p.2.2.2 * x = d * x := by dsimp [d]; ring
          rw [h1]
          dsimp [x]
          field_simp [hd]
        simp only [omega, zero_smul, smul_zero, sub_zero, zero_add, hcalc] at hq
        rw [AddCircle.coe_eq_zero_iff] at hq
        obtain ⟨k, hk⟩ := hq
        have hk' : (2 : ℝ) * (k : ℝ) = 1 := by
          have : (k : ℝ) = 1 / 2 := by simpa using hk
          linarith
        have hkz : (2 : ℤ) * k = 1 := by exact_mod_cast hk'
        omega
      exact ⟨hp1, hp2⟩
    · rintro ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩
      simp only [omega, hp1, hq1, smul_zero, sub_zero, zero_add, hp2, hq2]
      have : p.2.2.1 * (a * q.2.2.1) - a * p.2.2.1 * q.2.2.1 = 0 := by ring
      rw [this]
      rfl
  · intro b
    constructor
    · intro hb
      have h1 := hb (0, 0, 1, a) (by show (0 : UnitAddCircle) = 0 ∧ a = a * 1; simp)
      linarith
    · rintro rfl w ⟨_, hw2⟩
      exact hw2

private lemma part3_proof :
    ∀ μ : Measure Cylinder, IsProbabilityMeasure μ →
      (gaussian μ ↔ ∃ (p : Cylinder) (a : ℝ), 0 ≤ a ∧
        ∀ n z, transform μ n z =
          character p n z * Real.exp (-(a * (n : ℝ) ^ 2))) := by
  intro μ _
  constructor
  · rintro ⟨p, q, hcont, hnonneg, hpara, htrans⟩
    have hq00 : q 0 0 = 0 := by
      have h := hpara 0 0 0 0
      simp only [add_zero, sub_zero] at h
      linarith
    have hq_neg : ∀ n z, q (-n) (-z) = q n z := by
      intro n z
      have h := hpara 0 n 0 z
      simp only [zero_add, zero_sub, hq00, mul_zero] at h
      linarith
    have hq_nsmul : ∀ (k : ℕ) (n : ℤ) (z : UnitAddCircle),
        q ((k : ℤ) * n) (k • z) = (k : ℝ) ^ 2 * q n z := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro n z
        match k with
        | 0 => simp [hq00]
        | 1 => simp
        | m + 2 =>
          have h := hpara (((m + 1 : ℕ) : ℤ) * n) n ((m + 1) • z) z
          have hadd1 : ((m + 1 : ℕ) : ℤ) * n + n = ((m + 2 : ℕ) : ℤ) * n := by push_cast; ring
          have hsub1 : ((m + 1 : ℕ) : ℤ) * n - n = ((m : ℕ) : ℤ) * n := by push_cast; ring
          have hadd2 : (m + 1) • z + z = (m + 2) • z := by rw [← succ_nsmul]
          have hsub2 : (m + 1) • z - z = m • z := by rw [succ_nsmul, add_sub_cancel_right]
          rw [hadd1, hsub1, hadd2, hsub2, ih (m + 1) (by omega) n z, ih m (by omega) n z] at h
          push_cast at h ⊢
          linarith
    have hq0_zero : ∀ z : UnitAddCircle, q 0 z = 0 := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont 0).continuousOn
      intro z
      by_contra hne
      have hpos : 0 < q 0 z := lt_of_le_of_ne (hnonneg 0 z) (Ne.symm hne)
      obtain ⟨k, hk⟩ := exists_nat_gt (M / q 0 z)
      have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        by_cases hk_zero : k = 0
        · subst hk_zero; simp
        · have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk_zero)
          nlinarith
      have hbound : q 0 (k • z) ≤ M := by
        have h1 := hM (k • z) (Set.mem_univ _)
        rw [Real.norm_of_nonneg (hnonneg 0 (k • z))] at h1
        exact h1
      have hscale := hq_nsmul k 0 z
      rw [mul_zero] at hscale
      have hgt : M < (k : ℝ) ^ 2 * q 0 z := by
        have h1 : M < (k : ℝ) * q 0 z := (div_lt_iff₀ hpos).mp hk
        nlinarith
      linarith
    have hq_const_z : ∀ n z, q n z = q n 0 := by
      intro n z
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont n).continuousOn
      have hlin : ∀ k : ℕ, q n (k • z) = q n 0 + (k : ℝ) * (q n z - q n 0) := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          match k with
          | 0 => simp
          | 1 => simp
          | m + 2 =>
            have h := hpara n 0 ((m + 1) • z) z
            simp only [add_zero, sub_zero, hq0_zero z, mul_zero] at h
            have hadd2 : (m + 1) • z + z = (m + 2) • z := by rw [← succ_nsmul]
            have hsub2 : (m + 1) • z - z = m • z := by rw [succ_nsmul, add_sub_cancel_right]
            rw [hadd2, hsub2, ih (m + 1) (by omega), ih m (by omega)] at h
            push_cast at h ⊢
            linarith
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : 0 < q n 0 - q n z := by linarith
        obtain ⟨k, hk⟩ := exists_nat_gt (q n 0 / (q n 0 - q n z))
        have h1 : q n 0 < (k : ℝ) * (q n 0 - q n z) := (div_lt_iff₀ hdiff).mp hk
        have h2 := hlin k
        have h3 := hnonneg n (k • z)
        linarith
      · have hdiff : 0 < q n z - q n 0 := by linarith
        obtain ⟨k, hk⟩ := exists_nat_gt ((M - q n 0) / (q n z - q n 0))
        have h1 : M - q n 0 < (k : ℝ) * (q n z - q n 0) := (div_lt_iff₀ hdiff).mp hk
        have h2 := hlin k
        have h3 : q n (k • z) ≤ M := by
          have hb := hM (k • z) (Set.mem_univ _)
          rw [Real.norm_of_nonneg (hnonneg n (k • z))] at hb
          exact hb
        linarith
    refine ⟨p, q 1 0, hnonneg 1 0, ?_⟩
    intro n z
    rw [htrans n z, hq_const_z n z]
    congr 2
    have hqn : q n 0 = q 1 0 * (n : ℝ) ^ 2 := by
      have hsq : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
        have h := congrArg (fun k : ℤ => (k : ℝ)) (Int.natAbs_sq n)
        simpa using h
      rcases Int.natAbs_eq n with hn | hn
      · conv_lhs => rw [hn]
        have h := hq_nsmul n.natAbs 1 0
        simp only [mul_one, smul_zero] at h
        rw [h, hsq]
        ring
      · have hneg : q n 0 = q (-n) 0 := by
          have := hq_neg n 0
          simpa using this.symm
        rw [hneg]
        have hpos : -n = (n.natAbs : ℤ) := by omega
        rw [hpos]
        have h := hq_nsmul n.natAbs 1 0
        simp only [mul_one, smul_zero] at h
        rw [h, hsq]
        ring
    rw [hqn]
  · rintro ⟨p, a, ha, htrans⟩
    refine ⟨p, fun n _ => a * (n : ℝ) ^ 2, fun _ => continuous_const,
      fun n _ => by positivity, ?_, htrans⟩
    intro n m _ _
    push_cast
    ring

end OMA.S_mo_476732

theorem OMA.solution : type_of% @OMA.S_mo_476732.main :=
  ⟨OMA.S_mo_476732.part1_proof,
   OMA.S_mo_476732.part2_proof,
   OMA.S_mo_476732.part3_proof⟩
