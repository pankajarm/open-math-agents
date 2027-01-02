import OMAStatements.S_mo_409886_c2
open OMA.S_mo_409886_c2 Finset Real
open scoped ArithmeticFunction.vonMangoldt

private lemma countDiv (n N : ℕ) (hn : 0 < n) :
    N / n ≤ ((Icc 1 N).filter (fun m => n ∣ m)).card := by
  have h : (Icc 1 (N/n)).card ≤ ((Icc 1 N).filter (fun m => n ∣ m)).card := by
    apply card_le_card_of_injOn (fun k => k * n)
    · intro k hk
      have hm := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm.1 hn, (Nat.le_div_iff_mul_le hn).mp hm.2⟩,
        dvd_mul_left n k⟩
    · intro k _ l _ eq
      exact Nat.eq_of_mul_eq_mul_right hn eq
  simpa [Nat.card_Icc] using h

private lemma divisorCount (N : ℕ) :
    (∑ n ∈ Icc 1 N, (Λ n) * (↑(N/n) : ℝ)) ≤ ∑ m ∈ Icc 1 N, log (m:ℝ) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N, if n ∣ m then Λ n else 0 := by
      apply sum_le_sum
      intro n hn
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (countDiv n N (mem_Icc.mp hn).1))
        ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro m hm
      obtain ⟨hm0,hmN⟩ := mem_Icc.mp hm
      have h : (Icc 1 N).filter (fun n => n ∣ m) = m.divisors := by
        ext n
        rw [mem_filter, mem_Icc, Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2, by omega⟩,
          fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm0, (Nat.le_of_dvd hm0 h.1).trans hmN⟩, h.1⟩⟩
      rw [← sum_filter, h, ArithmeticFunction.vonMangoldt_sum]

private lemma shortBound (t X : ℝ) (hx : 1 ≤ X) :
    ‖short t X‖ ≤ (∑ m ∈ Icc 1 ⌊X⌋₊, log (m:ℝ)) / X ∧
      (∑ m ∈ Icc 1 ⌊X⌋₊, log (m:ℝ)) / X ≤ log X := by
  have hp : 0 < X := by linarith
  constructor
  · rw [le_div_iff₀ hp]
    refine le_trans ?_ (divisorCount ⌊X⌋₊)
    unfold short
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hp.le).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro n hn
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    have hc : (0:ℝ) < n := by exact_mod_cast hn0
    have hX : (n:ℝ) ≤ X := (Nat.le_floor_iff hp.le).mp (mem_Icc.mp hn).2
    have nonneg : 0 ≤ 1 - (n:ℝ)/X := sub_nonneg.mpr ((div_le_one hp).mpr hX)
    have hre : (point t).re = 1 := by simp [point]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_natCast_cpow_of_pos hn0,
      hre, rpow_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nonneg]
    have hlt := Nat.lt_floor_add_one (X/n)
    rw [Nat.floor_div_natCast] at hlt
    calc
      _ = Λ n * (X/n - 1) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) ArithmeticFunction.vonMangoldt_nonneg
  · rw [div_le_iff₀ hp]
    calc
      _ ≤ ∑ _m ∈ Icc 1 ⌊X⌋₊, log X := by
        apply sum_le_sum
        intro m hm
        have h : 0 < m := (mem_Icc.mp hm).1
        exact log_le_log (by positivity) ((Nat.le_floor_iff hp.le).mp (mem_Icc.mp hm).2)
      _ = log X * ⌊X⌋₊ := by simp [Nat.card_Icc, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hp.le) (log_nonneg hx)

theorem OMA.solution : type_of% @OMA.S_mo_409886_c2.main := by
  refine ⟨shortBound, ?_⟩
  intro t B C ht u X D ι γ M Z E hm hz hm' he hd
  have hl : 0 < log t := by linarith
  have hu : 2 < u := by dsimp [u]; linarith
  have hpos : 0 < u := by linarith
  have hx : 1 ≤ X := by dsimp [X]; nlinarith
  have hn : ‖Z‖ ≤ M := by
    refine hz.norm_le_of_bounded hm ?_
    intro i
    have hw : 0 ≤ weight t (γ i) := by unfold weight; positivity
    simp [phaseTerm, Complex.norm_exp, abs_of_nonneg hw]
  obtain ⟨h₁,h₂⟩ := shortBound t X hx
  have ht' : log X = 2 * log (log t) - 2 * log 2 := by
    rw [show X = (log t / 2)^2 from rfl, log_pow, log_div hl.ne' (by norm_num)]
    ring
  have hq : ‖D‖ ≤ (log t + B + 2 * ‖D‖) / u + log X + C / u := by
    have hm2 : M ≤ log t + B + 2 * ‖D‖ := by linarith [Complex.re_le_norm D]
    calc
      _ = ‖Z / (u:ℂ) - short t X + E‖ := by rw [← hd]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (by rw [norm_div,Complex.norm_real,Real.norm_eq_abs, abs_of_pos hpos]
                        exact div_le_div_of_nonneg_right (hn.trans hm2) hpos.le)
          (h₁.trans h₂))) he)
  refine ⟨riemannZeta_ne_zero_of_one_le_re (by simp [point]), ?_⟩
  have hdpos : 0 < 1 - 4 / log t := sub_pos.mpr ((div_lt_one hl).mpr ht)
  rw [le_div_iff₀ hdpos]
  rw [ht'] at hq
  dsimp [u] at hq
  field_simp at hq ⊢
  linarith
