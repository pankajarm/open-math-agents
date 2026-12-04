import OMAStatements.S_mo_259331
import Mathlib

namespace OMA.P259331

open OMA.S_mo_259331

theorem kernel_zero (n : ℕ) (c : ℝ) (g : ℕ → ℝ) : kernel n c g 0 = 0 := by
  simp [kernel]

theorem kernel_succ (n : ℕ) (c : ℝ) (g : ℕ → ℝ) (j : ℕ) :
    kernel n c g (j + 1) = up n c (j + 1) * g (min (j + 2) n) + down n c (j + 1) * g j +
      (1 - up n c (j + 1) - down n c (j + 1)) * g (j + 1) := by
  simp [kernel]

theorem coeffs (n : ℕ) (c : ℝ) (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) (hk : k ≤ n) :
    0 ≤ up n c k ∧ up n c k ≤ 1 ∧ 0 ≤ down n c k ∧ 0 ≤ 1 - up n c k - down n c k := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : 0 ≤ (k : ℝ) / n := by positivity
  have hx1 : (k : ℝ) / n ≤ 1 := by
    rw [div_le_one hnr]; exact_mod_cast hk
  have hd : down n c k = c * ((k : ℝ) / n) := by unfold down; ring
  unfold up
  rw [hd]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem rfacts (n : ℕ) (c : ℝ) (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) :
    0 < r n c ∧ r n c ≤ c / 2 ∧ r n c < 1 := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < r n c := by unfold r; positivity
  have h1 : r n c ≤ c / 2 := by
    unfold r
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact ⟨h0, h1, by linarith⟩

theorem part3 (n : ℕ) (c : ℝ) (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) (hk : k ≤ n) :
    kernel n c (potential n c) k ≤ (1 - delta n c) * potential n c k := by
  obtain ⟨hr0, hrc, hr1⟩ := rfacts n c hn hc0 hc1
  have hpot : ∀ m, potential n c m = 1 - (r n c) ^ m := fun m => rfl
  have hdel : delta n c = (1 - r n c) * (r n c) ^ n := rfl
  rcases k with _ | j
  · rw [kernel_zero, hpot]; simp
  obtain ⟨hu0, hu1, hd0, hw0⟩ := coeffs n c hn hc0 hc1 (j + 1) hk
  simp only [kernel_succ, hpot, hdel]
  set R := r n c with hR
  have hRj : 0 ≤ R ^ j := by positivity
  have h1r : 0 ≤ 1 - R := by linarith
  rcases Nat.lt_or_ge (j + 1) n with hlt | hge
  · rw [min_eq_left (by omega)]
    have hdown : down n c (j + 1) = 2 * R + c * j / n := by
      rw [hR]; unfold down r
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp; push_cast; ring
    have hcj : 0 ≤ c * j / n := by positivity
    have hpow : R ^ n ≤ R ^ (j + 1) := pow_le_pow_of_le_one hr0.le hr1.le hlt.le
    have hRn : 0 ≤ R ^ n := by positivity
    have hRj1 : 0 ≤ R ^ (j + 1) := by positivity
    have hupr : up n c (j + 1) * R ≤ R := by nlinarith
    have key : R ^ n * (1 - R ^ (j + 1)) ≤ R ^ j * (down n c (j + 1) - up n c (j + 1) * R) := by
      have e1 : R ^ n * (1 - R ^ (j + 1)) ≤ R ^ n := by nlinarith
      have e2 : R ^ (j + 1) = R ^ j * R := pow_succ R j
      have e3 : R ^ j * R ≤ R ^ j * (down n c (j + 1) - up n c (j + 1) * R) := by
        apply mul_le_mul_of_nonneg_left _ hRj; linarith
      linarith
    have key2 := mul_le_mul_of_nonneg_left key h1r
    have e4 : R ^ (j + 2) = R ^ j * R * R := by ring
    have e5 : R ^ (j + 1) = R ^ j * R := by ring
    rw [e4, e5]
    rw [e5] at key2
    nlinarith [key2]
  · have hnj : n = j + 1 := by omega
    rw [min_eq_right (by omega)]
    have hup : up n c (j + 1) = 0 := by
      unfold up; rw [hnj]
      have : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_self this]; ring
    have hdown : down n c (j + 1) = c := by
      unfold down; rw [hnj]
      have : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hup, hdown, hnj]
    have e5 : R ^ (j + 1) = R ^ j * R := by ring
    rw [e5]
    have hRj1 : 0 ≤ R ^ j * R := by positivity
    have key : R ^ j * R * (1 - R ^ j * R) ≤ c * R ^ j := by
      have e1 : R ^ j * R * (1 - R ^ j * R) ≤ R ^ j * R := by nlinarith
      have e3 : R ^ j * R ≤ R ^ j * c := by
        apply mul_le_mul_of_nonneg_left _ hRj; linarith
      linarith
    have key2 := mul_le_mul_of_nonneg_left key h1r
    nlinarith [key2]

theorem part4 (n : ℕ) (c : ℝ) (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ t k, k ≤ n → (1 - r n c) * survival n c t k ≤ potential n c k * (1 - delta n c) ^ t := by
  obtain ⟨hr0, hrc, hr1⟩ := rfacts n c hn hc0 hc1
  have hpot : ∀ m, potential n c m = 1 - (r n c) ^ m := fun m => rfl
  have hdel : delta n c = (1 - r n c) * (r n c) ^ n := rfl
  have hd1 : delta n c < 1 := by
    rw [hdel]
    have : (r n c) ^ n ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have : 0 < (r n c) ^ n := by positivity
    nlinarith
  intro t
  induction t with
  | zero =>
    intro k hk
    rcases k with _ | j
    · simp [survival, hpot]
    · simp only [survival, hpot, pow_zero, mul_one]
      simp only [Nat.add_one_ne_zero, if_false, mul_one]
      have : (r n c) ^ (j + 1) ≤ r n c := by
        calc (r n c) ^ (j + 1) ≤ (r n c) ^ 1 :=
              pow_le_pow_of_le_one hr0.le hr1.le (by omega)
          _ = r n c := pow_one _
      linarith
  | succ t ih =>
    intro k hk
    have hD : 0 ≤ (1 - delta n c) ^ t := pow_nonneg (by linarith) t
    rcases k with _ | j
    · simp [survival, kernel_zero, hpot]
    · have h3 := part3 n c hn hc0 hc1 (j + 1) hk
      obtain ⟨hu0, hu1, hd0, hw0⟩ := coeffs n c hn hc0 hc1 (j + 1) hk
      show (1 - r n c) * kernel n c (survival n c t) (j + 1) ≤ _
      rw [kernel_succ] at h3 ⊢
      have i1 := mul_le_mul_of_nonneg_left (ih (min (j + 2) n) (min_le_right _ _)) hu0
      have i2 := mul_le_mul_of_nonneg_left (ih j (by omega)) hd0
      have i3 := mul_le_mul_of_nonneg_left (ih (j + 1) hk) hw0
      have i4 := mul_le_mul_of_nonneg_left h3 hD
      rw [pow_succ]
      linear_combination i1 + i2 + i3 + i4

end OMA.P259331

theorem OMA.solution : type_of% @OMA.S_mo_259331.main := by
  intro n c hn hc0 hc1
  obtain ⟨hr0, hrc, hr1⟩ := OMA.P259331.rfacts n c hn hc0 hc1
  have hdel : OMA.S_mo_259331.delta n c =
      (1 - OMA.S_mo_259331.r n c) * (OMA.S_mo_259331.r n c) ^ n := rfl
  have hpos : 0 < OMA.S_mo_259331.delta n c := by rw [hdel]; have := pow_pos hr0 n; nlinarith
  have hd1 : OMA.S_mo_259331.delta n c < 1 := by
    rw [hdel]
    have : (OMA.S_mo_259331.r n c) ^ n ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have : 0 < (OMA.S_mo_259331.r n c) ^ n := by positivity
    nlinarith
  have h4 := OMA.P259331.part4 n c hn hc0 hc1
  refine ⟨hpos, hd1, fun k hk => OMA.P259331.part3 n c hn hc0 hc1 k hk, h4, ?_⟩
  intro T k hk
  have hpot0 : 0 ≤ OMA.S_mo_259331.potential n c k := by
    show 0 ≤ 1 - (OMA.S_mo_259331.r n c) ^ k
    have : (OMA.S_mo_259331.r n c) ^ k ≤ 1 := pow_le_one₀ hr0.le hr1.le
    linarith
  have hsum : (1 - OMA.S_mo_259331.r n c) *
      (∑ t ∈ Finset.range T, OMA.S_mo_259331.survival n c t k) ≤
      OMA.S_mo_259331.potential n c k *
        (∑ t ∈ Finset.range T, (1 - OMA.S_mo_259331.delta n c) ^ t) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun t _ => h4 t k hk)
  have hgeom := geom_sum_mul (1 - OMA.S_mo_259331.delta n c) T
  have hDT : 0 ≤ (1 - OMA.S_mo_259331.delta n c) ^ T := pow_nonneg (by linarith) T
  have h5 := mul_le_mul_of_nonneg_left hsum hpos.le
  nlinarith [h5, hgeom, mul_nonneg hpot0 hDT]
