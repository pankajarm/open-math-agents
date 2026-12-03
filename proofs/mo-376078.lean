import OMAStatements.S_mo_376078
import Mathlib

namespace OMA.W285

theorem part1 : ∀ η ε : ℝ, 0 < η → η < 1 → 0 < ε → ε < 1 →
      ∃ (d : ℝ) (α : ℕ) (f : ℕ → ℝ) (v : ℝ),
        0 < d ∧ η ^ (2 * α + 2) < d ∧ d ≤ η ^ (2 * α) ∧
        Filter.Tendsto f Filter.atTop (nhds v) ∧
        (∀ k : ℕ, |v - f k| ≤ η ^ (4 + 2 * (k : ℝ) * (1 - η))) ∧
        (∀ k : ℕ, η ^ (2 * k + 2) < d → d ≤ η ^ (2 * k) →
          (1 - η ^ 3) / (1 + η ^ 2) ^ k ≤ |f k| / d ∧
          |f k| / d ≤ (1 + η ^ 3) * (1 + η ^ 2) ^ k) ∧
        |v| / d < (1 - ε) * d ^ ε := by
  intro η ε h0 h1 he0 he1
  set α : ℕ := ⌈2 / η⌉₊ with hα
  have hαη : 2 ≤ (α : ℝ) * η := by
    have : 2 / η ≤ (α : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ h0] at this
    linarith
  set d : ℝ := η ^ (2 * α) with hd
  have hdpos : 0 < d := pow_pos h0 _
  refine ⟨d, α, fun k => if k = α then d else 0, 0, hdpos,
    pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega), le_refl _, ?_, ?_, ?_, ?_⟩
  · apply tendsto_atTop_of_eventually_const (i₀ := α + 1)
    intro k hk
    have : k ≠ α := by omega
    simp [this]
  · intro k
    by_cases hk : k = α
    · subst hk
      simp only [if_true, zero_sub, abs_neg]
      rw [abs_of_pos hdpos, hd, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge h0 h1.le
      push_cast
      nlinarith
    · simp only [hk, if_false, sub_zero, abs_zero]
      exact (Real.rpow_pos_of_pos h0 _).le
  · intro k hk1 hk2
    by_cases hk : k = α
    · subst hk
      simp only [if_true]
      rw [abs_of_pos hdpos, div_self hdpos.ne']
      have hK : 1 ≤ (1 + η ^ 2) ^ α := one_le_pow₀ (by nlinarith)
      have h3 : 0 < η ^ 3 := pow_pos h0 3
      constructor
      · rw [div_le_one (by positivity)]; linarith
      · nlinarith
    · exfalso
      rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
      · have : η ^ (2 * α) ≤ η ^ (2 * k + 2) := pow_le_pow_of_le_one h0.le h1.le (by omega)
        linarith
      · have : η ^ (2 * k) ≤ η ^ (2 * α + 2) := pow_le_pow_of_le_one h0.le h1.le (by omega)
        have : η ^ (2 * α + 2) < η ^ (2 * α) := pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
        linarith
  · simp only [abs_zero, zero_div]
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos hdpos _)

theorem part2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (η ε d : ℝ) (α : ℕ) (T U : E →ₗ[ℝ] E) (x y x₀ y₀ : E)
      (h0 : 0 < η) (h14 : η ≤ 1 / 4) (hηε : η ≤ ε / 8) (he0 : 0 < ε) (he1 : ε ≤ 1)
      (hd0 : 0 < d) (hd2 : d ≤ 1 / 2) (hdl : η ^ (2 * α + 2) < d) (hdu : d ≤ η ^ (2 * α))
      (hT1 : ∀ w, ‖T w‖ ≤ (1 + η ^ 2) ^ α * ‖w‖)
      (hT2 : ∀ w, ‖w‖ ≤ (1 + η ^ 2) ^ α * ‖T w‖)
      (hTU : ∀ w, ‖T w‖ ≤ 2 * ‖U w‖)
      (h1 : |‖T (x₀ - y₀)‖ - d| ≤ η ^ 6 * η ^ (2 * α))
      (h2 : ‖T (x - x₀)‖ ≤ η ^ 4 * η ^ (2 * α))
      (h3 : ‖U (y - y₀)‖ ≤ η ^ 4 * η ^ (2 * α)) :
      (1 - ε) * d ^ ε ≤ ‖x - y‖ / d ∧ ‖x - y‖ / d ≤ d ^ (-ε) := by
  set P : ℝ := η ^ (2 * α) with hP
  set K : ℝ := (1 + η ^ 2) ^ α with hK
  set c : ℝ := η ^ 4 + 3 * η ^ 2 with hc
  have hPpos : 0 < P := pow_pos h0 _
  have hK1 : 1 ≤ K := one_le_pow₀ (by nlinarith)
  have hKpos : 0 < K := by linarith
  have hdP : η ^ 2 * P < d := by
    have : η ^ (2 * α + 2) = η ^ 2 * P := by rw [hP, pow_add, mul_comm]
    linarith
  have hsplit : T (x - y) = T (x₀ - y₀) + T (x - x₀) - T (y - y₀) := by
    have : x - y = (x₀ - y₀) + (x - x₀) - (y - y₀) := by abel
    rw [this, map_sub, map_add]
  have hdiff : ‖T (x - y) - T (x₀ - y₀)‖ ≤ 3 * η ^ 4 * P := by
    have e : T (x - y) - T (x₀ - y₀) = T (x - x₀) - T (y - y₀) := by rw [hsplit]; abel
    rw [e]
    have := norm_sub_le (T (x - x₀)) (T (y - y₀))
    have := hTU (y - y₀)
    linarith
  have hab := abs_norm_sub_norm_le (T (x - y)) (T (x₀ - y₀))
  have herr : η ^ 6 * P + 3 * η ^ 4 * P ≤ c * d := by
    have : η ^ 6 * P + 3 * η ^ 4 * P = c * (η ^ 2 * P) := by rw [hc]; ring
    rw [this]
    have : 0 ≤ c := by positivity
    exact mul_le_mul_of_nonneg_left hdP.le this
  have hn1 : ‖T (x - y)‖ ≤ d + c * d := by
    have := (abs_le.1 hab).2; have := (abs_le.1 h1).2; linarith
  have hn2 : d - c * d ≤ ‖T (x - y)‖ := by
    have := (abs_le.1 hab).1; have := (abs_le.1 h1).1; linarith
  have hcη : c ≤ η := by
    have : η ^ 2 ≤ η / 4 := by nlinarith
    have : η ^ 4 ≤ η / 16 := by nlinarith
    linarith
  -- logarithm bounds
  set L : ℝ := - Real.log d with hLdef
  have hlog2 := Real.log_two_gt_d9
  have hL1 : Real.log 2 ≤ L := by
    have : Real.log d ≤ Real.log (1 / 2) := Real.log_le_log hd0 hd2
    rw [one_div, Real.log_inv] at this
    linarith
  have hL2 : 4 * (α : ℝ) * Real.log 2 ≤ L := by
    have a1 : Real.log d ≤ Real.log P := Real.log_le_log hd0 hdu
    have a2 : Real.log P = (2 * α : ℕ) * Real.log η := by rw [hP, Real.log_pow]
    have a3 : Real.log η ≤ Real.log (1 / 4) := Real.log_le_log h0 h14
    have a4 : Real.log (1 / 4 : ℝ) = - (2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have a5 : (0:ℝ) ≤ (2 * α : ℕ) := by positivity
    have a6 := mul_le_mul_of_nonneg_left a3 a5
    rw [a4] at a6
    push_cast at a6 a2
    linarith
  have hLge : 1 / 4 + (α : ℝ) ≤ L := by
    have : (0:ℝ) ≤ α := by positivity
    nlinarith
  have hLpos : 0 < L := by linarith
  have hkey : (α : ℝ) * η ^ 2 + c ≤ ε * L := by
    have a1 : 8 * η * (1 / 4 + (α : ℝ)) ≤ ε * L :=
      mul_le_mul (by linarith) hLge (by positivity) he0.le
    have : (0:ℝ) ≤ α := by positivity
    have : (α : ℝ) * η ^ 2 ≤ α * η := by
      apply mul_le_mul_of_nonneg_left _ this; nlinarith
    nlinarith
  have hKexp : K ≤ Real.exp ((α : ℝ) * η ^ 2) := by
    rw [hK, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    have := Real.add_one_le_exp (η ^ 2); linarith
  have hcexp : 1 + c ≤ Real.exp c := by have := Real.add_one_le_exp c; linarith
  have hdeps : d ^ ε = Real.exp (- (ε * L)) := by
    rw [Real.rpow_def_of_pos hd0, hLdef]; ring_nf
  have hdneg : d ^ (-ε) = Real.exp (ε * L) := by
    rw [Real.rpow_def_of_pos hd0, hLdef]; ring_nf
  have hxy1 := hT1 (x - y)
  have hxy2 := hT2 (x - y)
  constructor
  · rw [le_div_iff₀ hd0]
    have hprod : d ^ ε * K ≤ 1 := by
      rw [hdeps]
      calc Real.exp (- (ε * L)) * K ≤ Real.exp (- (ε * L)) * Real.exp ((α : ℝ) * η ^ 2) :=
            mul_le_mul_of_nonneg_left hKexp (Real.exp_pos _).le
        _ = Real.exp (- (ε * L) + (α : ℝ) * η ^ 2) := by rw [Real.exp_add]
        _ ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    have hpos : 0 ≤ d ^ ε := (Real.rpow_pos_of_pos hd0 _).le
    have s1 : (1 - ε) * d ^ ε * d * K ≤ (1 - ε) * d := by
      have : (1 - ε) * d ^ ε * d * K = ((1 - ε) * d) * (d ^ ε * K) := by ring
      rw [this]
      have : 0 ≤ (1 - ε) * d := mul_nonneg (by linarith) hd0.le
      exact mul_le_of_le_one_right this hprod
    have s2 : (1 - ε) * d ≤ d - c * d := by
      have := mul_le_mul_of_nonneg_right (show 1 - ε ≤ 1 - c by linarith) hd0.le
      linarith
    have s3 : (1 - ε) * d ^ ε * d * K ≤ ‖x - y‖ * K := by
      rw [mul_comm (‖x - y‖)]; linarith
    exact le_of_mul_le_mul_right s3 hKpos
  · rw [div_le_iff₀ hd0, hdneg]
    have s1 : ‖x - y‖ ≤ K * (1 + c) * d := by
      have : K * ‖T (x - y)‖ ≤ K * (d + c * d) := mul_le_mul_of_nonneg_left hn1 hKpos.le
      have e : K * (d + c * d) = K * (1 + c) * d := by ring
      linarith
    have s2 : K * (1 + c) ≤ Real.exp (ε * L) := by
      calc K * (1 + c) ≤ Real.exp ((α : ℝ) * η ^ 2) * Real.exp c :=
            mul_le_mul hKexp hcexp (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((α : ℝ) * η ^ 2 + c) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (ε * L) := Real.exp_le_exp.2 hkey
    have := mul_le_mul_of_nonneg_right s2 hd0.le
    linarith

end OMA.W285

theorem OMA.solution : type_of% @OMA.S_mo_376078.main := by
  refine ⟨OMA.W285.part1, ?_⟩
  intro E _ _ η ε d α T U x y x₀ y₀ h0 h14 hηε he0 he1 hd0 hd2 hdl hdu hT1 hT2 hTU h1 h2 h3
  exact OMA.W285.part2 E η ε d α T U x y x₀ y₀ h0 h14 hηε he0 he1 hd0 hd2 hdl hdu hT1 hT2 hTU h1 h2 h3
