import OMAStatements.S_arxiv_2504_18739
import Mathlib

namespace OMA.W262

open OMA.S_arxiv_2504_18739

lemma coeff_pos : 0 < coeff 2 := by
  unfold coeff
  apply div_pos
  · exact Real.Gamma_pos_of_pos (by positivity)
  · exact Real.rpow_pos_of_pos Real.pi_pos _

lemma K_nonneg (m : Lattice 2) : 0 ≤ sampled (0 : Fin 2) 0 m := by
  unfold sampled radius
  apply div_nonneg
  · rw [mul_assoc]; exact mul_nonneg coeff_pos.le (mul_self_nonneg _)
  · positivity

lemma K_pt (a b : ℕ) (hb : b ≤ a) :
    coeff 2 / (4 * ((a : ℝ) + 1) ^ 2) ≤
      sampled (0 : Fin 2) 0 (![(a : ℤ) + 1, (b : ℤ) + 1] : Lattice 2) := by
  unfold sampled radius embed
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  have hc := coeff_pos
  set A : ℝ := (a : ℝ) + 1 with hA
  set B : ℝ := (b : ℝ) + 1 with hB
  have hA1 : 1 ≤ A := by rw [hA]; have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; linarith
  have hB1 : 1 ≤ B := by rw [hB]; have : (0 : ℝ) ≤ b := Nat.cast_nonneg b; linarith
  have hBA : B ≤ A := by rw [hA, hB]; have : (b : ℝ) ≤ a := by exact_mod_cast hb
                         linarith
  have h4 : Real.sqrt (A ^ 2 + B ^ 2) ^ (2 + 2) = (A ^ 2 + B ^ 2) ^ 2 := by
    rw [pow_add, ← mul_pow, Real.mul_self_sqrt (by positivity)]
  rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : A ^ 2 + B ^ 2 ≤ 2 * A ^ 2 := by nlinarith
  have h2 : (A ^ 2 + B ^ 2) ^ 2 ≤ 4 * A ^ 4 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]

lemma K_row (a : ℕ) :
    coeff 2 / (4 * ((a : ℝ) + 1)) ≤
      ∑ i ∈ Finset.range (a + 1),
        sampled (0 : Fin 2) 0 (![(a : ℤ) + 1, (i : ℤ) + 1] : Lattice 2) := by
  calc coeff 2 / (4 * ((a : ℝ) + 1))
      = ∑ i ∈ Finset.range (a + 1), coeff 2 / (4 * ((a : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => K_pt a i (by
        have := Finset.mem_range.mp hi; omega)

lemma norm_one (u : Finset (Lattice 2)) (k : ℕ) (hu : u.card = k ^ 2) :
    finiteNorm u 2 (fun _ => (1 : ℝ)) = k := by
  unfold finiteNorm
  simp only [abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, hu]
  have := Real.pow_rpow_inv_natCast (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (two_ne_zero)
  push_cast at this ⊢
  exact this

lemma per_y (N : ℕ) (y : Lattice 2)
    (hy : y ∈ Fintype.piFinset fun _ => (Finset.range N).map Nat.castEmbedding) :
    coeff 2 / 4 * ∑ a ∈ Finset.range N, (1 / ((a : ℝ) + 1)) ≤
      ∑ x ∈ Fintype.piFinset (fun _ => (Finset.range (2 * N)).map Nat.castEmbedding),
        sampled (0 : Fin 2) 0 (x - y) := by
  let I := (Finset.range N).sigma (fun a => Finset.range (a + 1))
  let φ : (Σ _ : ℕ, ℕ) → Lattice 2 := fun i => y + ![(i.1 : ℤ) + 1, (i.2 : ℤ) + 1]
  have hinj : Set.InjOn φ I := by
    intro i _ j _ hij
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    simp [φ] at h0 h1
    exact Sigma.ext h0 (heq_of_eq h1)
  have hsub : I.image φ ⊆
      Fintype.piFinset (fun _ => (Finset.range (2 * N)).map Nat.castEmbedding) := by
    intro x hx
    obtain ⟨⟨a, b⟩, hi, rfl⟩ := Finset.mem_image.mp hx
    simp only [I, Finset.mem_sigma, Finset.mem_range] at hi
    rw [Fintype.mem_piFinset] at hy ⊢
    intro j
    obtain ⟨k, hk, hkj⟩ := Finset.mem_map.mp (hy j)
    rw [Finset.mem_range] at hk
    rw [Finset.mem_map]
    have e : φ ⟨a, b⟩ j = (k : ℤ) + ![(a : ℤ) + 1, (b : ℤ) + 1] j := by
      rw [show (k : ℤ) = y j from hkj]; rfl
    rw [e]
    fin_cases j
    · refine ⟨k + a + 1, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · simp; ring
    · refine ⟨k + b + 1, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · simp; ring
  calc coeff 2 / 4 * ∑ a ∈ Finset.range N, (1 / ((a : ℝ) + 1))
      = ∑ a ∈ Finset.range N, coeff 2 / (4 * ((a : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        field_simp
    _ ≤ ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range (a + 1),
          sampled (0 : Fin 2) 0 (![(a : ℤ) + 1, (b : ℤ) + 1] : Lattice 2) :=
        Finset.sum_le_sum fun a _ => K_row a
    _ = ∑ i ∈ I, sampled (0 : Fin 2) 0 (φ i - y) := by
        rw [Finset.sum_sigma]
        simp [φ]
    _ = ∑ x ∈ I.image φ, sampled (0 : Fin 2) 0 (x - y) := (Finset.sum_image (f := fun x => sampled (0 : Fin 2) 0 (x - y)) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => K_nonneg _

end OMA.W262

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_18739.main) := by
  intro h
  obtain ⟨C, -, hs⟩ := (h 2 le_rfl 2 (by norm_num)).2 0
  obtain ⟨hC0, hb⟩ := hs.1.1
  have hc := OMA.W262.coeff_pos
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    (8 * C / OMA.S_arxiv_2504_18739.coeff 2)).exists
  set H := ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1)) with hH
  have key := hb (Fintype.piFinset fun _ => (Finset.range N).map Nat.castEmbedding)
    (Fintype.piFinset fun _ => (Finset.range (2 * N)).map Nat.castEmbedding)
    (fun _ => 1) (fun _ => 1)
  rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num,
    OMA.W262.norm_one _ N (by simp), OMA.W262.norm_one _ (2 * N) (by simp)] at key
  have lower : (N : ℝ) ^ 2 * (OMA.S_arxiv_2504_18739.coeff 2 / 4 * H) ≤
      ∑ x ∈ Fintype.piFinset (fun _ => (Finset.range (2 * N)).map Nat.castEmbedding),
        ∑ y ∈ Fintype.piFinset (fun _ => (Finset.range N).map Nat.castEmbedding),
          (fun _ => (1 : ℝ)) x * OMA.S_arxiv_2504_18739.sampled (0 : Fin 2) 0 (x - y) *
            (fun _ => (1 : ℝ)) y := by
    rw [Finset.sum_comm]
    simp only [one_mul, mul_one]
    calc (N : ℝ) ^ 2 * (OMA.S_arxiv_2504_18739.coeff 2 / 4 * H)
        = ∑ y ∈ Fintype.piFinset (fun _ => (Finset.range N).map Nat.castEmbedding),
            (OMA.S_arxiv_2504_18739.coeff 2 / 4 * H) := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp
      _ ≤ _ := Finset.sum_le_sum fun y hy => OMA.W262.per_y N y hy
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp at hH
      rw [hH] at hN
      have : 0 ≤ 8 * C / OMA.S_arxiv_2504_18739.coeff 2 := by positivity
      linarith
    · exact h0
  have hH : 2 * C < OMA.S_arxiv_2504_18739.coeff 2 / 4 * H := by
    rw [div_lt_iff₀ hc] at hN
    linarith
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have := le_abs_self (∑ x ∈ Fintype.piFinset (fun _ => (Finset.range (2 * N)).map Nat.castEmbedding),
        ∑ y ∈ Fintype.piFinset (fun _ => (Finset.range N).map Nat.castEmbedding),
          (fun _ => (1 : ℝ)) x * OMA.S_arxiv_2504_18739.sampled (0 : Fin 2) 0 (x - y) *
            (fun _ => (1 : ℝ)) y)
  push_cast at key
  nlinarith [mul_lt_mul_of_pos_left hH hN2]

