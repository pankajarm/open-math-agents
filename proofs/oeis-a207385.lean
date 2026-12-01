import OMAStatements.S_oeis_a207385
import Mathlib

namespace W232

open Real

lemma h_mono {t s : ℝ} (ht : 3 ≤ t) (hts : t ≤ s) : t / log t ≤ s / log s := by
  have he : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have h1 : log s / s ≤ log t / t :=
    Real.log_div_self_antitoneOn (show exp 1 ≤ t from le_trans he ht)
      (show exp 1 ≤ s from le_trans he (le_trans ht hts)) hts
  have hlt : 1 ≤ log t := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans he ht)
  have hls : 1 ≤ log s := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans he (le_trans ht hts))
  have tpos : 0 < t := by linarith
  have spos : 0 < s := by linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  rw [div_le_div_iff₀ spos tpos] at h1
  nlinarith

lemma log3_ge : 1 ≤ log 3 := by
  have he : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he

lemma log3_le : log 3 ≤ 2 * log 2 := by
  rw [← Real.log_rpow (by norm_num)]
  exact Real.log_le_log (by norm_num) (by norm_num)

lemma log4_eq : log 4 = 2 * log 2 := by
  rw [← Real.log_rpow (by norm_num)]; norm_num

lemma log2_gt : 1/2 < log 2 := by have := Real.log_two_gt_d9; linarith
lemma log2_lt : log 2 < 1 := by have := Real.log_two_lt_d9; linarith

-- t = n + 1 ≥ 2
lemma L1 (t : ℝ) (ht : 2 ≤ t) (hint : t = 2 ∨ 3 ≤ t) : t / log t < 1 + (t+1) / log (t+1) := by
  rcases hint with rfl | h3
  · norm_num
    have a := log3_le; have b := log2_gt; have c := log3_ge
    rw [div_lt_iff₀ (by linarith)]
    have : 3 / log 3 * log 2 ≥ 3 / 2 := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (by linarith)]; nlinarith
    nlinarith
  · have := h_mono h3 (show t ≤ t + 1 by linarith); linarith

lemma L2 (t : ℝ) (ht : 2 ≤ t) (hint : t = 2 ∨ 3 ≤ t) : (t+1) / log (t+1) ≤ 1 + t / log t := by
  rcases hint with rfl | h3
  · norm_num
    have b := log2_lt; have c := log3_ge; have b2 := log2_gt
    have x : 3 / log 3 ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have y : 2 ≤ 2 / log 2 := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  · have he : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hlt : 1 ≤ log t := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans he h3)
    have hl2 : log t ≤ log (t+1) := Real.log_le_log (by linarith) (by linarith)
    have a : (t+1) / log (t+1) ≤ (t+1) / log t :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) hl2
    have b : (t+1) / log t = t / log t + 1 / log t := by ring
    have c : 1 / log t ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith

lemma L3 (t : ℝ) (ht : 2 ≤ t) (hint : t = 2 ∨ 3 ≤ t) : t / log t ≤ (t+2) / log (t+2) := by
  rcases hint with rfl | h3
  · norm_num [log4_eq]
    have b2 := log2_gt
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  · exact h_mono h3 (by linarith)

end W232

namespace W232
open OMA.S_oeis_a207385

lemma Lfacts (n : ℕ) (hn : 1 ≤ n) :
    logTerms n < logTerms (n+1) ∧ logTerms (n+1) ≤ logTerms n + 2 ∧
    logTerms n + 2 ≤ logTerms (n+2) := by
  have ht : (2:ℝ) ≤ (n:ℝ) + 1 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hint : (n:ℝ) + 1 = 2 ∨ 3 ≤ (n:ℝ) + 1 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · left; have : n = 1 := by omega
      subst this; norm_num
    · right; have : (2:ℝ) ≤ n := by exact_mod_cast h
      linarith
  have a := L1 _ ht hint
  have b := L2 _ ht hint
  have c := L3 _ ht hint
  unfold logTerms
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · have e : (n:ℝ) + 1 + 1 = ((n:ℝ)+1) + 1 := rfl
    linarith
  · linarith
  · have e : (n:ℝ) + 2 + 1 = ((n:ℝ)+1) + 2 := by ring
    rw [e]; linarith

lemma Lmono (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) : logTerms a < logTerms b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · exact lt_trans (ih h) (Lfacts b (by omega)).1
    · subst h; exact (Lfacts a ha).1

lemma Lmono' (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : logTerms a ≤ logTerms b := by
  rcases Nat.lt_or_eq_of_le hab with h | h
  · exact (Lmono a b ha h).le
  · rw [h]

lemma pc_succ (n : ℕ) : Nat.primeCounting (n+1) ≤ Nat.primeCounting n + 1 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]
  split_ifs <;> omega

lemma Pnat_mono (a b : ℕ) (hab : a < b) : a + Nat.primeCounting a < b + Nat.primeCounting b := by
  have := Nat.monotone_primeCounting hab.le
  omega

lemma Pmono (a b : ℕ) (hab : a < b) : primeTerms a < primeTerms b := by
  unfold primeTerms
  exact_mod_cast Pnat_mono a b hab

lemma Pstep (n : ℕ) : primeTerms (n+1) ≤ primeTerms n + 2 := by
  unfold primeTerms
  have := pc_succ n
  have h : n + 1 + Nat.primeCounting (n+1) ≤ n + Nat.primeCounting n + 2 := by omega
  exact_mod_cast h

lemma encard_123 (X : Set ℝ) (h1 : 1 ≤ X.encard) (h3 : X.encard ≤ 3) :
    X.encard ∈ ({1, 2, 3} : Set ℕ∞) := by
  have hf : X.Finite := Set.finite_of_encard_le_coe h3
  rw [← hf.cast_ncard_eq] at h1 h3 ⊢
  have a : 1 ≤ X.ncard := by exact_mod_cast h1
  have b : X.ncard ≤ 3 := by exact_mod_cast h3
  interval_cases X.ncard <;> simp

lemma triple_le (a b c : ℝ) (X : Set ℝ) (h : X ⊆ {a, b, c}) : X.encard ≤ 3 := by
  refine le_trans (Set.encard_le_encard h) ?_
  refine le_trans (Set.encard_insert_le _ _) ?_
  have : ({b, c} : Set ℝ).encard ≤ 2 := by
    refine le_trans (Set.encard_insert_le _ _) ?_
    rw [Set.encard_singleton]; norm_num
  calc ({b, c} : Set ℝ).encard + 1 ≤ 2 + 1 := by gcongr
    _ = 3 := by norm_num

lemma partA (n : ℕ) (hn : 1 ≤ n) :
    rankStep primeTerms logTerms n ∈ ({1, 2, 3} : Set ℕ∞) := by
  unfold rankStep
  apply encard_123
  · rw [Set.one_le_encard_iff_nonempty]
    refine ⟨primeTerms (n+1), ⟨Pmono n (n+1) (by omega), le_rfl⟩, Or.inl ⟨n+1, by simp, rfl⟩⟩
  · classical
    by_cases hex : ∃ m, 1 ≤ m ∧ logTerms m ∈ Set.Ioc (primeTerms n) (primeTerms (n+1))
    · let m0 := Nat.find hex
      have hm0 : 1 ≤ m0 ∧ logTerms m0 ∈ Set.Ioc (primeTerms n) (primeTerms (n+1)) :=
        Nat.find_spec hex
      apply triple_le (primeTerms (n+1)) (logTerms m0) (logTerms (m0+1))
      rintro x ⟨hx, hxr⟩
      rcases hxr with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
      · have hm1 : m = n + 1 := by
          rcases lt_trichotomy m (n+1) with h | h | h
          · have : m ≤ n := by omega
            rcases Nat.lt_or_eq_of_le this with h' | h'
            · exact absurd hx.1 (not_lt.mpr (Pmono m n h').le)
            · subst h'; exact absurd hx.1 (lt_irrefl _)
          · exact h
          · exact absurd hx.2 (not_le.mpr (Pmono (n+1) m h))
        subst hm1; simp
      · have hm' : 1 ≤ m := hm
        have hge : m0 ≤ m := Nat.find_min' hex ⟨hm', hx⟩
        have hle : m ≤ m0 + 1 := by
          by_contra hc
          have a1 := Lmono' (m0+2) m (by omega) (by omega)
          have a2 := (Lfacts m0 hm0.1).2.2
          have a3 := Pstep n
          have a4 := hm0.2.1
          have a5 := hx.2
          linarith
        rcases Nat.lt_or_eq_of_le hge with h | h
        · have : m = m0 + 1 := by omega
          subst this; simp
        · subst h; simp
    · apply triple_le (primeTerms (n+1)) (primeTerms (n+1)) (primeTerms (n+1))
      rintro x ⟨hx, hxr⟩
      rcases hxr with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
      · have hm1 : m = n + 1 := by
          rcases lt_trichotomy m (n+1) with h | h | h
          · have : m ≤ n := by omega
            rcases Nat.lt_or_eq_of_le this with h' | h'
            · exact absurd hx.1 (not_lt.mpr (Pmono m n h').le)
            · subst h'; exact absurd hx.1 (lt_irrefl _)
          · exact h
          · exact absurd hx.2 (not_le.mpr (Pmono (n+1) m h))
        subst hm1; simp
      · exact absurd ⟨m, hm, hx⟩ hex

lemma partB (n : ℕ) (hn : 1 ≤ n) :
    rankStep logTerms primeTerms n ∈ ({1, 2, 3} : Set ℕ∞) := by
  unfold rankStep
  have hF := Lfacts n hn
  apply encard_123
  · rw [Set.one_le_encard_iff_nonempty]
    exact ⟨logTerms (n+1), ⟨hF.1, le_rfl⟩, Or.inl ⟨n+1, by simp, rfl⟩⟩
  · have hpos : 0 ≤ logTerms n := by
      unfold logTerms
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      have : 0 < Real.log ((n:ℝ)+1) := Real.log_pos (by linarith)
      have : 0 ≤ ((n:ℝ)+1) / Real.log ((n:ℝ)+1) := div_nonneg (by linarith) this.le
      linarith
    apply triple_le (logTerms (n+1)) (((⌊logTerms n⌋₊ + 1 : ℕ)) : ℝ)
      (((⌊logTerms n⌋₊ + 2 : ℕ)) : ℝ)
    rintro x ⟨hx, hxr⟩
    rcases hxr with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · have hm' : 1 ≤ m := hm
      have hm1 : m = n + 1 := by
        rcases lt_trichotomy m (n+1) with h | h | h
        · have := Lmono' m n hm' (by omega)
          exact absurd hx.1 (not_lt.mpr this)
        · exact h
        · exact absurd hx.2 (not_le.mpr (Lmono (n+1) m (by omega) h))
      subst hm1; simp
    · set j := m + Nat.primeCounting m with hj
      have hPj : primeTerms m = (j : ℝ) := rfl
      rw [hPj] at hx ⊢
      have a1 : ⌊logTerms n⌋₊ < j := (Nat.floor_lt hpos).mpr hx.1
      have a2 : (j : ℝ) < ((⌊logTerms n⌋₊ + 3 : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one (logTerms n)
        push_cast
        linarith [hx.2, hF.2.1]
      have a3 : j < ⌊logTerms n⌋₊ + 3 := by exact_mod_cast a2
      have : j = ⌊logTerms n⌋₊ + 1 ∨ j = ⌊logTerms n⌋₊ + 2 := by omega
      rcases this with h | h
      · rw [h]; simp
      · rw [h]; simp

end W232

theorem OMA.solution : type_of% @OMA.S_oeis_a207385.main :=
  fun n hn => ⟨W232.partA n hn, W232.partB n hn⟩

