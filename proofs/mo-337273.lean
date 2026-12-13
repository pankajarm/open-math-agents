import OMAStatements.S_mo_337273
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_337273

theorem x198_b_part1 (N : ℕ) (hN : 0 < N) (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1)
    (k : Fin N → ℤ) (hk : k ≠ 0) : 1 ≤ torusEigenvalue hN ε k := by
  unfold torusEigenvalue
  have hS : 0 ≤ ∑ j ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), ((k j : ℝ) ^ 2) :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hinv : 1 ≤ ε⁻¹ ^ 2 := one_le_pow₀ (one_le_inv₀ he |>.mpr he1)
  by_cases h0 : k ⟨0, hN⟩ = 0
  · obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
      by_contra h; push Not at h; exact hk (funext h)
    have hj0 : j ≠ ⟨0, hN⟩ := by rintro rfl; exact hj h0
    have hj1 : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ k j ^ 2 := by nlinarith [sq_nonneg (k j), Int.one_le_abs hj, sq_abs (k j)]
      exact_mod_cast this
    have hle : (k j : ℝ) ^ 2 ≤ ∑ j ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), ((k j : ℝ) ^ 2) :=
      Finset.single_le_sum (f := fun j => ((k j : ℝ) ^ 2)) (fun j _ => sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩)
    nlinarith [sq_nonneg ((k ⟨0, hN⟩ : ℝ))]
  · have h1 : (1 : ℝ) ≤ (k ⟨0, hN⟩ : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ k ⟨0, hN⟩ ^ 2 := by
        nlinarith [Int.one_le_abs h0, sq_abs (k ⟨0, hN⟩)]
      exact_mod_cast this
    nlinarith

theorem x198_b_part1b (N : ℕ) (hN : 0 < N) (ε : ℝ) :
    ∃ k : Fin N → ℤ, k ≠ 0 ∧ torusEigenvalue hN ε k = 1 := by
  refine ⟨Pi.single ⟨0, hN⟩ 1, ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, hN⟩
    simp at this
  · unfold torusEigenvalue
    have : ∑ j ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N),
        (((Pi.single (⟨0, hN⟩ : Fin N) (1 : ℤ) : Fin N → ℤ) j : ℝ) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
      simp
    rw [this]; simp

theorem x198_b_part2 (N : ℕ) (c : ℝ) (hc : Real.pi ^ 2 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ torusDiamSq N ε < c := by
  have hpi : 0 < Real.pi ^ 2 := by positivity
  set M : ℝ := ((N - 1 : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set δ : ℝ := c / Real.pi ^ 2 - 1 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ, sub_pos, lt_div_iff₀ hpi]; linarith
  refine ⟨min 1 (δ / (2 * (M + 1))), ?_, min_le_left _ _, ?_⟩
  · apply lt_min one_pos; positivity
  · unfold torusDiamSq
    rw [← hM]
    set ε := min 1 (δ / (2 * (M + 1)))
    have he0 : 0 < ε := by apply lt_min one_pos; positivity
    have he1 : ε ≤ 1 := min_le_left _ _
    have he2 : ε ≤ δ / (2 * (M + 1)) := min_le_right _ _
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have hMe : M * ε ≤ δ / 2 := by
      have : (M + 1) * ε ≤ δ / 2 := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * (M + 1))] at he2
        nlinarith
      nlinarith
    have : M * ε ^ 2 < δ := by nlinarith [mul_le_mul_of_nonneg_left hsq hM0]
    have hc' : c = Real.pi ^ 2 * (1 + δ) := by
      rw [hδ]; field_simp; ring
    rw [hc']
    exact mul_lt_mul_of_pos_left (by linarith) hpi

theorem OMA.solution : type_of% @OMA.S_mo_337273.main := by
  intro N hN
  refine ⟨fun ε he he1 => ⟨x198_b_part1 N hN ε he he1, x198_b_part1b N hN ε⟩,
    x198_b_part2 N, ?_⟩
  intro c_N h
  by_contra hc
  push Not at hc
  obtain ⟨ε, he, he1, hD⟩ := x198_b_part2 N c_N hc
  have hD0 : 0 < torusDiamSq N ε := by unfold torusDiamSq; positivity
  have := h ε he he1
  rw [div_le_one hD0] at this
  linarith
