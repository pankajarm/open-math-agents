import OMAStatements.S_mo_434166_c2

/-!
Proof of `OMA.S_mo_434166_c2.main`.
Credit: @pankajarm; parent statement statements/mo-434166.lean by @caa1982 (pull request 21960);
parent proof proofs/mo-434166.lean by @Stefano299 (pull request 26691).
-/

namespace OMA.S_mo_434166_c2

/-! ### Part 1: LCM and prime-power divisibility core lemma -/

private lemma finset_lcm_ne_zero (s : Finset ℕ) (hs : ∀ x ∈ s, x ≠ 0) : s.lcm id ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.lcm_insert]
      have ha0 : a ≠ 0 := hs a (Finset.mem_insert_self a s)
      have hs0 : s.lcm id ≠ 0 := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
      exact Nat.lcm_ne_zero ha0 hs0

private lemma prime_pow_not_dvd_finset_lcm {p a : ℕ} (hp : Nat.Prime p) (ha : 1 ≤ a)
    (s : Finset ℕ) (hs0 : ∀ x ∈ s, x ≠ 0) (hs : ∀ x ∈ s, ¬ p ^ a ∣ x) :
    ¬ p ^ a ∣ s.lcm id := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.lcm_empty, Nat.dvd_one]
      have hgt : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
      omega
  | insert x s hxs ih =>
      rw [Finset.lcm_insert]
      have hx0 : x ≠ 0 := hs0 x (Finset.mem_insert_self x s)
      have hl0 : s.lcm id ≠ 0 := finset_lcm_ne_zero s fun y hy => hs0 y (Finset.mem_insert_of_mem hy)
      have hnx : ¬ p ^ a ∣ x := hs x (Finset.mem_insert_self x s)
      have hnl : ¬ p ^ a ∣ s.lcm id :=
        ih (fun y hy => hs0 y (Finset.mem_insert_of_mem hy))
          (fun y hy => hs y (Finset.mem_insert_of_mem hy))
      intro hdvd
      change p ^ a ∣ Nat.lcm x (s.lcm id) at hdvd
      have hlcm0 : Nat.lcm x (s.lcm id) ≠ 0 := Nat.lcm_ne_zero hx0 hl0
      rw [hp.pow_dvd_iff_le_factorization hlcm0, Nat.factorization_lcm hx0 hl0,
        Finsupp.sup_apply, le_sup_iff] at hdvd
      rcases hdvd with hx_le | hl_le
      · exact hnx ((hp.pow_dvd_iff_le_factorization hx0).mpr hx_le)
      · exact hnl ((hp.pow_dvd_iff_le_factorization hl0).mpr hl_le)

private lemma prime_pow_dvd_sum_pow {k n p e : ℕ} (hk : 1 ≤ k) (hp : Nat.Prime p) (he : 1 ≤ e)
    (hlo : p ^ e ≤ n) (hhi : n < 2 * p ^ e) {m : ℤ} (hF : F k n = (m : ℚ)) :
    (p ^ e) ^ k ∣ ∑ j ∈ Finset.Icc 1 n, j ^ k := by
  set q : ℕ := p ^ e
  have hq_pos : 0 < q := pow_pos hp.pos e
  have hq_mem : q ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hlo⟩
  set L : ℕ := (Finset.Icc 1 n).lcm id
  have hs0 : ∀ x ∈ Finset.Icc 1 n, x ≠ 0 := by
    intro x hx
    have := (Finset.mem_Icc.mp hx).1
    omega
  have hL_ne0 : L ≠ 0 := finset_lcm_ne_zero _ hs0
  have hL_pos : 0 < L := Nat.pos_of_ne_zero hL_ne0
  have hq_dvd_L : q ∣ L := Finset.dvd_lcm hq_mem
  have hp_succ_not_dvd_L : ¬ p ^ (e + 1) ∣ L := by
    refine prime_pow_not_dvd_finset_lcm hp (by omega) (Finset.Icc 1 n) hs0 fun x hx hdvd => ?_
    have hx_pos : 0 < x := by
      have := (Finset.mem_Icc.mp hx).1
      omega
    have hx_le : x ≤ n := (Finset.mem_Icc.mp hx).2
    have hpe_le : p ^ (e + 1) ≤ x := Nat.le_of_dvd hx_pos hdvd
    have h2p : 2 * p ^ e ≤ p ^ (e + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right (p ^ e) hp.two_le
    omega
  let c : ℕ → ℕ := fun j => (L / j) ^ k
  have hq_not_dvd_cq : ¬ p ∣ c q := by
    intro hdvd
    have hp_dvd_div : p ∣ L / q := hp.dvd_of_dvd_pow hdvd
    have hmul : p ^ (e + 1) ∣ L := by
      rw [pow_succ, ← Nat.mul_div_cancel' hq_dvd_L]
      exact mul_dvd_mul_left q hp_dvd_div
    exact hp_succ_not_dvd_L hmul
  have hp_dvd_other : ∀ j ∈ (Finset.Icc 1 n).erase q, p ∣ c j := by
    intro j hj
    have hj_ne_q : j ≠ q := (Finset.mem_erase.mp hj).1
    have hj_mem : j ∈ Finset.Icc 1 n := (Finset.mem_erase.mp hj).2
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj_mem).1
    have hj_le : j ≤ n := (Finset.mem_Icc.mp hj_mem).2
    have hj_ne0 : j ≠ 0 := ne_of_gt hj_pos
    have hq_not_dvd_j : ¬ q ∣ j := by
      intro ⟨t, ht⟩
      have ht_pos : 1 ≤ t := by
        by_contra ht0
        have : t = 0 := by omega
        subst this
        omega
      have ht_lt : t < 2 := by nlinarith
      have : t = 1 := by omega
      subst this
      exact hj_ne_q (by omega)
    have hj_dvd_L : j ∣ L := Finset.dvd_lcm hj_mem
    have hdiv_ne0 : L / j ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hj_dvd_L
      rw [h0, mul_zero] at this
      exact hL_ne0 this.symm
    have hfac_j : j.factorization p < e := by
      by_contra hge
      push Not at hge
      exact hq_not_dvd_j ((hp.pow_dvd_iff_le_factorization hj_ne0).mpr hge)
    have hfac_L : e ≤ L.factorization p := (hp.pow_dvd_iff_le_factorization hL_ne0).mp hq_dvd_L
    have hfac_mul : L.factorization p = j.factorization p + (L / j).factorization p := by
      have heq := Nat.mul_div_cancel' hj_dvd_L
      conv_lhs => rw [← heq]
      rw [Nat.factorization_mul hj_ne0 hdiv_ne0, Finsupp.add_apply]
    have hfac_div : 1 ≤ (L / j).factorization p := by omega
    have hp_dvd_div : p ∣ L / j := by
      have := (hp.pow_dvd_iff_le_factorization hdiv_ne0).mpr hfac_div
      simpa using this
    exact dvd_pow hp_dvd_div (by omega)
  have hp_not_dvd_sum : ¬ p ∣ ∑ j ∈ Finset.Icc 1 n, c j := by
    rw [← Finset.add_sum_erase _ _ hq_mem]
    have hrest : p ∣ ∑ j ∈ (Finset.Icc 1 n).erase q, c j := Finset.dvd_sum hp_dvd_other
    intro hsum
    exact hq_not_dvd_cq ((Nat.dvd_add_left hrest).mp hsum)
  have hclear : (L : ℚ) ^ k * (∑ j ∈ Finset.Icc 1 n, 1 / (j : ℚ) ^ k) =
      ((∑ j ∈ Finset.Icc 1 n, c j : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_dvd_L : j ∣ L := Finset.dvd_lcm hj
    have hj_ne0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hs0 j hj)
    have hdiv_cast : ((L / j : ℕ) : ℚ) = (L : ℚ) / (j : ℚ) :=
      Nat.cast_div hj_dvd_L hj_ne0
    simp only [c, Nat.cast_pow, hdiv_cast, div_pow, one_div]
    ring
  have hQ_eq : ((∑ j ∈ Finset.Icc 1 n, j ^ k : ℕ) : ℚ) * ((∑ j ∈ Finset.Icc 1 n, c j : ℕ) : ℚ) =
      (m : ℚ) * ((L ^ k : ℕ) : ℚ) := by
    have hS : (∑ j ∈ Finset.Icc 1 n, (j : ℚ) ^ k) = ((∑ j ∈ Finset.Icc 1 n, j ^ k : ℕ) : ℚ) := by
      simp
    calc ((∑ j ∈ Finset.Icc 1 n, j ^ k : ℕ) : ℚ) * ((∑ j ∈ Finset.Icc 1 n, c j : ℕ) : ℚ)
        = (∑ j ∈ Finset.Icc 1 n, (j : ℚ) ^ k) *
            ((L : ℚ) ^ k * (∑ j ∈ Finset.Icc 1 n, 1 / (j : ℚ) ^ k)) := by rw [hS, hclear]
      _ = F k n * (L : ℚ) ^ k := by unfold F; ring
      _ = (m : ℚ) * ((L ^ k : ℕ) : ℚ) := by rw [hF, Nat.cast_pow]
  have hm_nonneg : 0 ≤ m := by
    have hpos_lhs : (0 : ℚ) ≤ ((∑ j ∈ Finset.Icc 1 n, j ^ k : ℕ) : ℚ) *
        ((∑ j ∈ Finset.Icc 1 n, c j : ℕ) : ℚ) := by positivity
    have hpos_Lk : (0 : ℚ) < ((L ^ k : ℕ) : ℚ) := by positivity
    have hmQ : (0 : ℚ) ≤ (m : ℚ) := by nlinarith
    exact_mod_cast hmQ
  have hnat_eq : (∑ j ∈ Finset.Icc 1 n, j ^ k) * (∑ j ∈ Finset.Icc 1 n, c j) =
      m.toNat * L ^ k := by
    have hcast : (((∑ j ∈ Finset.Icc 1 n, j ^ k) * (∑ j ∈ Finset.Icc 1 n, c j) : ℕ) : ℚ) =
        ((m.toNat * L ^ k : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul, hQ_eq]
      have hm_eq : (m.toNat : ℚ) = (m : ℚ) := by
        have h1 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
        exact_mod_cast h1
      rw [hm_eq]
    exact_mod_cast hcast
  have hqk_dvd : q ^ k ∣ (∑ j ∈ Finset.Icc 1 n, j ^ k) * (∑ j ∈ Finset.Icc 1 n, c j) := by
    rw [hnat_eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hq_dvd_L k) m.toNat
  have hcop : Nat.Coprime (q ^ k) (∑ j ∈ Finset.Icc 1 n, c j) := by
    have hp_cop : Nat.Coprime p (∑ j ∈ Finset.Icc 1 n, c j) :=
      hp.coprime_iff_not_dvd.mpr hp_not_dvd_sum
    dsimp only [q]
    rw [← pow_mul]
    exact hp_cop.pow_left (e * k)
  exact hcop.dvd_of_dvd_mul_right hqk_dvd

/-! ### Part 2: General case k ≥ 2 -/

private lemma exists_coprime_pair {n : ℕ} (hn : 3 ≤ n) :
    ∃ (r p : ℕ), 1 ≤ r ∧ Nat.Prime p ∧ p ≠ 2 ∧
      2 ^ r ≤ n ∧ n < 2 * 2 ^ r ∧
      p ≤ n ∧ n < 2 * p ∧
      n < 2 ^ r * p ∧ n ^ 3 < (2 ^ r * p) ^ 2 := by
  by_cases h16 : 16 ≤ n
  · let r : ℕ := Nat.log 2 n
    have hr1 : 1 ≤ r := by
      have : 4 ≤ r := by
        exact Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 4 ≤ n)
      omega
    have h2r_le : 2 ^ r ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h2r_gt : n < 2 * 2 ^ r := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      rwa [pow_succ'] at this
    obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
    have hp_ne2 : p ≠ 2 := by omega
    have hp_le_n : p ≤ n := by omega
    have hp_gt2 : n < 2 * p := by omega
    have h4M : n ^ 2 < 4 * (2 ^ r * p) := by
      have h1 : n + 1 ≤ 2 * 2 ^ r := by omega
      have h2 : n + 1 ≤ 2 * p := by omega
      have h3 : (n + 1) * (n + 1) ≤ (2 * 2 ^ r) * (2 * p) := Nat.mul_le_mul h1 h2
      nlinarith
    have hM_gt_n : n < 2 ^ r * p := by nlinarith
    have hM2_gt : n ^ 3 < (2 ^ r * p) ^ 2 := by
      have hsq : n ^ 4 < (4 * (2 ^ r * p)) ^ 2 := by nlinarith
      have h16n : 16 * n ^ 3 ≤ n ^ 4 := by
        calc 16 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) h16
          _ = n ^ 4 := by ring
      nlinarith
    exact ⟨r, p, hr1, hp_prime, hp_ne2, h2r_le, h2r_gt, hp_le_n, hp_gt2, hM_gt_n, hM2_gt⟩
  · have hlt16 : n < 16 := by omega
    interval_cases n
    · exact ⟨1, 3, by omega, by norm_num, by omega, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 3, by omega, by norm_num, by omega, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 3, by omega, by norm_num, by omega, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 5, by omega, by norm_num, by omega, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 5, by omega, by norm_num, by omega, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 5, by omega, by norm_num, by omega, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 5, by omega, by norm_num, by omega, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 7, by omega, by norm_num, by omega, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 7, by omega, by norm_num, by omega, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 7, by omega, by norm_num, by omega, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 7, by omega, by norm_num, by omega, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 11, by omega, by norm_num, by omega, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 11, by omega, by norm_num, by omega, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩

private lemma pow_gt_succ {M n k : ℕ} (hk : 2 ≤ k) (h1 : n < M) (h2 : n ^ 3 < M ^ 2) :
    n ^ (k + 1) < M ^ k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hle : n ^ t ≤ M ^ t := Nat.pow_le_pow_left (le_of_lt h1) t
  have hpos : 0 < M ^ t := pow_pos (by omega) t
  calc n ^ (2 + t + 1) = n ^ 3 * n ^ t := by ring
    _ ≤ n ^ 3 * M ^ t := Nat.mul_le_mul_left (n ^ 3) hle
    _ < M ^ 2 * M ^ t := Nat.mul_lt_mul_of_pos_right h2 hpos
    _ = M ^ (2 + t) := by ring

private lemma general_k_ge_two (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    (∃ m : ℤ, F k n = m) ↔ n = 1 := by
  constructor
  · rintro ⟨m, hF⟩
    by_contra hne1
    by_cases hn2 : n = 2
    · subst hn2
      have hdvd := prime_pow_dvd_sum_pow (by omega) Nat.prime_two le_rfl (by norm_num)
        (by norm_num) hF
      have hsum : ∑ j ∈ Finset.Icc 1 2, j ^ k = 1 + 2 ^ k := by
        rw [show Finset.Icc 1 2 = {1, 2} from by decide]
        simp
      rw [pow_one, hsum] at hdvd
      have hdvd1 : 2 ^ k ∣ 1 := (Nat.dvd_add_left (dvd_refl (2 ^ k))).mp hdvd
      have hle : 2 ^ k ≤ 1 := Nat.le_of_dvd one_pos hdvd1
      have hge4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    · have hn3 : 3 ≤ n := by omega
      obtain ⟨r, p, hr1, hp, hp2, h2r_le, h2r_gt, hp_le, hp_gt, hM_gt, hM2_gt⟩ :=
        exists_coprime_pair hn3
      have hdvd2 : (2 ^ r) ^ k ∣ ∑ j ∈ Finset.Icc 1 n, j ^ k :=
        prime_pow_dvd_sum_pow (by omega) Nat.prime_two hr1 h2r_le h2r_gt hF
      have hdvd_p : p ^ k ∣ ∑ j ∈ Finset.Icc 1 n, j ^ k := by
        have h := prime_pow_dvd_sum_pow (by omega) hp le_rfl (by simpa using hp_le)
          (by simpa using hp_gt) hF
        simpa using h
      have hcop : Nat.Coprime ((2 ^ r) ^ k) (p ^ k) := by
        have h2p : Nat.Coprime 2 p :=
          (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
            hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
        rw [← pow_mul]
        exact (h2p.pow_left (r * k)).pow_right k
      have hdvd_prod : (2 ^ r * p) ^ k ∣ ∑ j ∈ Finset.Icc 1 n, j ^ k := by
        rw [mul_pow]
        exact hcop.mul_dvd_of_dvd_of_dvd hdvd2 hdvd_p
      have hsum_pos : 0 < ∑ j ∈ Finset.Icc 1 n, j ^ k := by
        refine Finset.sum_pos (fun j hj => pow_pos (Finset.mem_Icc.mp hj).1 k)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      have hle_sum : (2 ^ r * p) ^ k ≤ ∑ j ∈ Finset.Icc 1 n, j ^ k :=
        Nat.le_of_dvd hsum_pos hdvd_prod
      have hsum_le : ∑ j ∈ Finset.Icc 1 n, j ^ k ≤ n ^ (k + 1) := by
        calc ∑ j ∈ Finset.Icc 1 n, j ^ k
            ≤ ∑ _j ∈ Finset.Icc 1 n, n ^ k :=
                Finset.sum_le_sum fun j hj => Nat.pow_le_pow_left (Finset.mem_Icc.mp hj).2 k
          _ = n * n ^ k := by simp
          _ = n ^ (k + 1) := by rw [pow_succ']
      have hstrict : n ^ (k + 1) < (2 ^ r * p) ^ k := pow_gt_succ hk hM_gt hM2_gt
      omega
  · rintro rfl
    exact ⟨1, by simp [F]⟩

/-! ### Part 3: Complete classification for k = 1 -/

private lemma sum_Icc_one_eq (n : ℕ) : 2 * ∑ j ∈ Finset.Icc 1 n, j = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
      ring

private lemma k_eq_one_classification :
    (∀ n : ℕ, 1 ≤ n → ((∃ m : ℤ, F 1 n = m) ↔ n = 1 ∨ n = 3)) ∧
    F 1 1 = 1 ∧ F 1 3 = 11 := by
  have hF1 : F 1 1 = 1 := by simp [F]
  have hF3 : F 1 3 = 11 := by
    unfold F
    rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide]
    norm_num
  refine ⟨fun n hn => ⟨?_, ?_⟩, hF1, hF3⟩
  · rintro ⟨m, hF⟩
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · right
      have hn2 : 2 ≤ n := by omega
      let r : ℕ := Nat.log 2 n
      have hr1 : 1 ≤ r := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ n)
      have h2r_le : 2 ^ r ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h2r_gt : n < 2 * 2 ^ r := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
        rwa [pow_succ'] at this
      have hdvd2 : 2 ^ r ∣ ∑ j ∈ Finset.Icc 1 n, j := by
        have h := prime_pow_dvd_sum_pow le_rfl Nat.prime_two hr1 h2r_le h2r_gt hF
        simpa using h
      have hdvd2_prod : 2 ^ (r + 1) ∣ n * (n + 1) := by
        rw [← sum_Icc_one_eq n, pow_succ']
        exact mul_dvd_mul_left 2 hdvd2
      have hcop_nn1 : Nat.Coprime n (n + 1) := by
        rw [Nat.coprime_self_add_right]
        exact Nat.coprime_one_right n
      have hfac_or : 2 ^ (r + 1) ∣ n ∨ 2 ^ (r + 1) ∣ n + 1 := by
        have hne0 : n * (n + 1) ≠ 0 := by positivity
        rw [Nat.prime_two.pow_dvd_iff_le_factorization hne0,
          Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply] at hdvd2_prod
        by_cases h2n : 2 ∣ n
        · left
          have hnot2 : ¬ 2 ∣ n + 1 := by omega
          have h0 : (n + 1).factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hnot2
          rw [h0, add_zero] at hdvd2_prod
          exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hdvd2_prod
        · right
          have h0 : n.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd h2n
          rw [h0, zero_add] at hdvd2_prod
          exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hdvd2_prod
      have h2r1_dvd_n1 : 2 ^ (r + 1) ∣ n + 1 := by
        rcases hfac_or with hdn | hdn1
        · have hle : 2 ^ (r + 1) ≤ n := Nat.le_of_dvd (by omega) hdn
          rw [pow_succ'] at hle
          omega
        · exact hdn1
      have hn_eq : n + 1 = 2 ^ (r + 1) := by
        have hle1 : 2 ^ (r + 1) ≤ n + 1 := Nat.le_of_dvd (by omega) h2r1_dvd_n1
        have hle2 : n + 1 ≤ 2 ^ (r + 1) := by rw [pow_succ']; omega
        omega
      by_cases hr_eq1 : r = 1
      · rw [hr_eq1] at hn_eq
        omega
      · exfalso
        have hr2 : 2 ≤ r := by omega
        have h2r_ge4 : 4 ≤ 2 ^ r := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr2
        obtain ⟨p, hp, hp_gt, hp_le⟩ :=
          Nat.exists_prime_lt_and_le_two_mul (2 ^ r - 1) (by omega)
        have hp_ge : 2 ^ r ≤ p := by omega
        have hp_lt_n : p < n := by
          have : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
          omega
        have h2p_gt_n : n < 2 * p := by
          have : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
          omega
        have hp_ne2 : p ≠ 2 := by omega
        have hdvd_p : p ∣ ∑ j ∈ Finset.Icc 1 n, j := by
          have h := prime_pow_dvd_sum_pow le_rfl hp le_rfl (by simpa using le_of_lt hp_lt_n)
            (by simpa using h2p_gt_n) hF
          simpa using h
        have hp_dvd_prod : p ∣ n * (n + 1) := by
          rw [← sum_Icc_one_eq n]
          exact dvd_mul_of_dvd_right hdvd_p 2
        rw [hn_eq] at hp_dvd_prod
        have hcop_p2 : Nat.Coprime p (2 ^ (r + 1)) := by
          have h2p : Nat.Coprime p 2 :=
            (hp.coprime_iff_not_dvd).mpr fun hd =>
              hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
          exact h2p.pow_right (r + 1)
        have hp_dvd_n : p ∣ n := hcop_p2.dvd_of_dvd_mul_right hp_dvd_prod
        obtain ⟨t, ht⟩ := hp_dvd_n
        have ht_ge2 : 2 ≤ t := by
          by_contra hlt
          have : t = 0 ∨ t = 1 := by omega
          rcases this with rfl | rfl <;> omega
        have : 2 * p ≤ n := by nlinarith
        omega
  · rintro (rfl | rfl)
    · exact ⟨1, hF1⟩
    · exact ⟨11, hF3⟩

end OMA.S_mo_434166_c2

open OMA.S_mo_434166_c2

theorem OMA.solution : type_of% @OMA.S_mo_434166_c2.main :=
  ⟨fun n hn => ⟨general_k_ge_two 2 (by norm_num) n hn, general_k_ge_two 3 (by norm_num) n hn⟩,
    general_k_ge_two, k_eq_one_classification⟩
