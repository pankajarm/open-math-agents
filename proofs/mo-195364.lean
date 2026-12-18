import OMAStatements.S_mo_195364
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_195364

private lemma hasRingSLP_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (k : ℕ) (x : R)
    (hx : HasRingSLP k x) : HasRingSLP k (φ x) := by
  obtain ⟨v, hv0, hvk, hstep⟩ := hx
  refine ⟨fun i => φ (v i), by simp [hv0], by simp [hvk], fun i => ?_⟩
  obtain ⟨a, b, ha, hb, hop⟩ := hstep i
  refine ⟨a, b, ha, hb, ?_⟩
  rcases hop with h | h | h
  · left; simp [h]
  · right; left; simp [h]
  · right; right; simp [h]

private lemma prod_X_sub_dvd_of_roots (m : ℕ) (f : Polynomial ℤ)
    (hroots : ∀ j : ℕ, 1 ≤ j → j ≤ m → f.IsRoot (j : ℤ)) :
    (∏ j ∈ Finset.Icc 1 m, (Polynomial.X - Polynomial.C (j : ℤ))) ∣ f := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun j hj1 hjm => hroots j hj1 (by omega))
    obtain ⟨q, hq⟩ := hm
    have hq_root : q.IsRoot ((m + 1 : ℕ) : ℤ) := by
      have hf0 : f.eval ((m + 1 : ℕ) : ℤ) = 0 := hroots (m + 1) (by omega) le_rfl
      rw [hq, Polynomial.eval_mul, Polynomial.eval_prod] at hf0
      have hprod_ne : (∏ j ∈ Finset.Icc 1 m,
          (Polynomial.X - Polynomial.C (j : ℤ)).eval ((m + 1 : ℕ) : ℤ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        rw [Finset.mem_Icc] at hj
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        omega
      exact (mul_eq_zero.mp hf0).resolve_left hprod_ne
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    refine ⟨r, ?_⟩
    rw [hIcc, Finset.prod_insert hnotmem, hq, hr]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_195364.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Functoriality of HasRingSLP
    intro R S _ _ φ k x hx
    exact hasRingSLP_map φ k x hx
  · -- Part 2: Modular factoring from factorial multiples
    intro k m N p M hSLP hfac hN hp1 hpm hpN hNM
    refine ⟨?_, ?_, ?_, Nat.gcd_dvd_right M.natAbs N⟩
    · exact hasRingSLP_map (Int.castRingHom (ZMod N)) k M hSLP
    · have hp_fac : p ∣ m.factorial := Nat.dvd_factorial (by omega) hpm
      have hp_M : (p : ℤ) ∣ M := dvd_trans (Int.ofNat_dvd.mpr hp_fac) hfac
      have hp_abs : p ∣ M.natAbs := Int.natCast_dvd.mp hp_M
      have hp_gcd : p ∣ Nat.gcd M.natAbs N := Nat.dvd_gcd hp_abs hpN
      have hgcd_pos : 0 < Nat.gcd M.natAbs N := Nat.gcd_pos_of_pos_right M.natAbs hN
      have hle : p ≤ Nat.gcd M.natAbs N := Nat.le_of_dvd hgcd_pos hp_gcd
      omega
    · have hle : Nat.gcd M.natAbs N ≤ N := Nat.le_of_dvd hN (Nat.gcd_dvd_right M.natAbs N)
      have hne : Nat.gcd M.natAbs N ≠ N := by
        intro heq
        have hN_abs : N ∣ M.natAbs := heq ▸ Nat.gcd_dvd_left M.natAbs N
        exact hNM (Int.natCast_dvd.mpr hN_abs)
      omega
  · -- Part 3: Polynomial-to-factorial bridge
    intro k m f hSLP hf0 hroots
    have heval_prod : ∀ n : ℕ, (∏ j ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (j : ℤ))).eval 0 =
        (-1 : ℤ) ^ n * (n.factorial : ℤ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
        rw [hIcc, Finset.prod_insert hnotmem, Polynomial.eval_mul, ih]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
          Nat.factorial_succ, Nat.cast_mul, pow_succ]
        ring
    obtain ⟨q, hq⟩ := prod_X_sub_dvd_of_roots m f hroots
    have hf0_eq : f.eval 0 = (m.factorial : ℤ) * ((-1 : ℤ) ^ m * q.eval 0) := by
      have := congrArg (Polynomial.eval 0) hq
      rw [Polynomial.eval_mul, heval_prod m] at this
      linarith
    refine ⟨(-1 : ℤ) ^ m * q.eval 0, ?_, hf0_eq, ?_⟩
    · intro ha0
      rw [ha0, mul_zero] at hf0_eq
      exact hf0 hf0_eq
    · rw [← hf0_eq]
      obtain ⟨v, hv0, hv1, hvf, hstep⟩ := hSLP
      refine ⟨fun i => (v i).eval 0, by simp [hv0], by simp [hvf], fun i => ?_⟩
      by_cases hi0 : i.val = 0
      · refine ⟨0, 0, by simp, by simp, Or.inr (Or.inl ?_)⟩
        have hidx : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = 1 := by ext; simp [hi0]
        dsimp only
        rw [hidx, hv1, hv0]
        simp
      · let j : Fin k := ⟨i.val - 1, by omega⟩
        obtain ⟨a, b, ha, hb, hop⟩ := hstep j
        simp only [j] at ha hb
        refine ⟨a, b, by omega, by omega, ?_⟩
        have hidx : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = ⟨j.val + 2, by omega⟩ := by
          ext; simp [j]; omega
        dsimp only
        rw [hidx]
        rcases hop with h | h | h
        · left; simp [h]
        · right; left; simp [h]
        · right; right; simp [h]
  · -- Part 4: Sharp double-exponential integer SLP bound
    constructor
    · intro k n hSLP
      obtain ⟨v, hv0, hvk, hstep⟩ := hSLP
      have hbound : ∀ j (hj : j < k + 1), |v ⟨j, hj⟩| ≤ (2 : ℤ) ^ (2 ^ j) := by
        intro j
        induction j using Nat.strongRecOn with
        | ind j ih =>
          cases j with
          | zero =>
            intro hj
            have h0 : (⟨0, hj⟩ : Fin (k + 1)) = 0 := rfl
            rw [h0, hv0]
            norm_num
          | succ j =>
            intro hj
            obtain ⟨a, b, ha, hb, hop⟩ := hstep ⟨j, by omega⟩
            dsimp only at ha hb
            have hva : |v a| ≤ (2 : ℤ) ^ (2 ^ j) := by
              calc |v a| ≤ (2 : ℤ) ^ (2 ^ a.val) := ih a.val (by omega) a.isLt
                _ ≤ (2 : ℤ) ^ (2 ^ j) := by
                  have h2 : 2 ^ a.val ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) ha
                  exact pow_le_pow_right₀ (by norm_num) h2
            have hvb : |v b| ≤ (2 : ℤ) ^ (2 ^ j) := by
              calc |v b| ≤ (2 : ℤ) ^ (2 ^ b.val) := ih b.val (by omega) b.isLt
                _ ≤ (2 : ℤ) ^ (2 ^ j) := by
                  have h2 : 2 ^ b.val ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hb
                  exact pow_le_pow_right₀ (by norm_num) h2
            have hsq : (2 : ℤ) ^ (2 ^ j) * (2 : ℤ) ^ (2 ^ j) = (2 : ℤ) ^ (2 ^ (j + 1)) := by
              rw [← pow_add, pow_succ, mul_two]
            have hge2 : (2 : ℤ) ≤ (2 : ℤ) ^ (2 ^ j) := by
              have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
              calc (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
                _ ≤ (2 : ℤ) ^ (2 ^ j) := pow_le_pow_right₀ (by norm_num) this
            rcases hop with h | h | h
            · rw [h]
              calc |v a + v b| ≤ |v a| + |v b| := abs_add_le _ _
                _ ≤ (2 : ℤ) ^ (2 ^ j) + (2 : ℤ) ^ (2 ^ j) := add_le_add hva hvb
                _ = 2 * (2 : ℤ) ^ (2 ^ j) := by ring
                _ ≤ (2 : ℤ) ^ (2 ^ j) * (2 : ℤ) ^ (2 ^ j) :=
                    mul_le_mul_of_nonneg_right hge2 (by positivity)
                _ = (2 : ℤ) ^ (2 ^ (j + 1)) := hsq
            · rw [h]
              calc |v a - v b| ≤ |v a| + |v b| := abs_sub _ _
                _ ≤ (2 : ℤ) ^ (2 ^ j) + (2 : ℤ) ^ (2 ^ j) := add_le_add hva hvb
                _ = 2 * (2 : ℤ) ^ (2 ^ j) := by ring
                _ ≤ (2 : ℤ) ^ (2 ^ j) * (2 : ℤ) ^ (2 ^ j) :=
                    mul_le_mul_of_nonneg_right hge2 (by positivity)
                _ = (2 : ℤ) ^ (2 ^ (j + 1)) := hsq
            · rw [h, abs_mul]
              calc |v a| * |v b| ≤ (2 : ℤ) ^ (2 ^ j) * (2 : ℤ) ^ (2 ^ j) :=
                    mul_le_mul hva hvb (abs_nonneg _) (by positivity)
                _ = (2 : ℤ) ^ (2 ^ (j + 1)) := hsq
      rw [← hvk]
      exact hbound k (Nat.lt_succ_self k)
    · intro k
      let v : Fin (k + 2) → ℤ := fun i =>
        if i.val = 0 then 1 else (2 : ℤ) ^ (2 ^ (i.val - 1))
      refine ⟨v, by simp [v], by simp [v], fun i => ?_⟩
      by_cases hi0 : i.val = 0
      · refine ⟨0, 0, by simp, by simp, Or.inl ?_⟩
        simp [v, hi0]
      · refine ⟨⟨i.val, by omega⟩, ⟨i.val, by omega⟩, le_rfl, le_rfl, Or.inr (Or.inr ?_)⟩
        simp only [v, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, hi0]
        have hsub : i.val = (i.val - 1) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ, mul_two, pow_add]
  · -- Part 5: Sharp exponential polynomial degree bound
    constructor
    · intro k f hSLP
      obtain ⟨v, hv0, hv1, hvf, hstep⟩ := hSLP
      have hdeg : ∀ j (hj : j < k + 2), (v ⟨j, hj⟩).natDegree ≤ 2 ^ (j - 1) := by
        intro j
        induction j using Nat.strongRecOn with
        | ind j ih =>
          cases j with
          | zero =>
            intro hj
            have h0 : (⟨0, hj⟩ : Fin (k + 2)) = 0 := rfl
            rw [h0, hv0]
            simp
          | succ j =>
            intro hj
            cases j with
            | zero =>
              have h1 : (⟨1, hj⟩ : Fin (k + 2)) = 1 := rfl
              rw [h1, hv1]
              simp
            | succ i =>
              obtain ⟨a, b, ha, hb, hop⟩ := hstep ⟨i, by omega⟩
              dsimp only at ha hb
              have hva : (v a).natDegree ≤ 2 ^ i := by
                calc (v a).natDegree ≤ 2 ^ (a.val - 1) := ih a.val (by omega) a.isLt
                  _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
              have hvb : (v b).natDegree ≤ 2 ^ i := by
                calc (v b).natDegree ≤ 2 ^ (b.val - 1) := ih b.val (by omega) b.isLt
                  _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
              have hle : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
              have hadd : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ, mul_two]
              change (v ⟨i + 2, hj⟩).natDegree ≤ 2 ^ (i + 1)
              rcases hop with h | h | h
              · rw [h]
                exact (Polynomial.natDegree_add_le _ _).trans (max_le (hva.trans hle) (hvb.trans hle))
              · rw [h]
                exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hva.trans hle) (hvb.trans hle))
              · rw [h]
                exact (Polynomial.natDegree_mul_le).trans (by omega)
      rw [← hvf]
      simpa using hdeg (k + 1) (by omega)
    · intro k
      let v : Fin (k + 2) → Polynomial ℤ := fun i =>
        if i.val = 0 then 1 else Polynomial.X ^ (2 ^ (i.val - 1))
      refine ⟨v, by simp [v], by simp [v], by simp [v], fun i => ?_⟩
      refine ⟨⟨i.val + 1, by omega⟩, ⟨i.val + 1, by omega⟩, le_rfl, le_rfl, Or.inr (Or.inr ?_)⟩
      simp only [v, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hsub : i.val + 2 - 1 = i.val + 1 := by omega
      rw [hsub, pow_succ, mul_two, pow_add]
