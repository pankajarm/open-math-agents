import OMAStatements.S_mo_92176
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_92176

theorem OMA.x197w5_card_image {m : ℕ} : ∀ {R : ℕ} (T : ParallelTree m R),
    (Finset.univ.image (evalTree T)).card ≤ 2 ^ (m * R) := by
  intro R T
  induction T with
  | leaf out =>
    simp only [Nat.mul_zero, pow_zero]
    refine (Finset.card_le_one).2 ?_
    intro a ha b hb
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    rfl
  | @node R pairs next ih =>
    have hsub : Finset.univ.image (evalTree (ParallelTree.node pairs next)) ⊆
        Finset.univ.biUnion (fun b : Fin m → Bool => Finset.univ.image (evalTree (next b))) := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨σ, rfl⟩ := hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
      exact ⟨_, σ, rfl⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ b : Fin m → Bool, (Finset.univ.image (evalTree (next b))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _b : Fin m → Bool, 2 ^ (m * R) := Finset.sum_le_sum (fun b _ => ih b)
      _ = 2 ^ (m * (R + 1)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
            Fintype.card_fin]
          ring

theorem OMA.x197w5_part1 (m R : ℕ) (T : ParallelTree m R)
    (h : ∀ σ : Equiv.Perm (Fin (2 * m)), evalTree T σ = σ) :
    (2 * m).factorial ≤ 2 ^ (m * R) := by
  have himg : Finset.univ.image (evalTree T) = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨x, h x⟩
  have := OMA.x197w5_card_image T
  rw [himg, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
  exact this

theorem OMA.x197w5_part2 (n : ℕ) : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have h1 := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  have he : 0 < Real.exp 1 ^ n := pow_pos (Real.exp_pos 1) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_pow, div_le_iff₀ he]
  rw [div_le_iff₀ hf] at h1
  rw [← Real.exp_nat_mul, mul_one]
  linarith [h1]

theorem OMA.x197w5_part3 (m R : ℕ) (T : ParallelTree m R) (hm : 1 ≤ m)
    (h : ∀ σ : Equiv.Perm (Fin (2 * m)), evalTree T σ = σ) :
    2 * (Real.log (2 * (m : ℝ)) / Real.log 2) - 2 / Real.log 2 ≤ (R : ℝ) := by
  have h1 := OMA.x197w5_part1 m R T h
  have h2 := OMA.x197w5_part2 (2 * m)
  have h1' : ((2 * m).factorial : ℝ) ≤ (2 : ℝ) ^ (m * R) := by exact_mod_cast h1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) / Real.exp 1 := by
    apply div_pos _ (Real.exp_pos 1); push_cast; linarith
  have h3 : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) ≤ (2 : ℝ) ^ (m * R) := le_trans h2 h1'
  have h4 := Real.log_le_log (pow_pos hpos _) h3
  rw [Real.log_pow, Real.log_pow, Real.log_div (by positivity) (Real.exp_pos 1).ne',
    Real.log_exp] at h4
  push_cast at h4
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5 : 2 * (Real.log (2 * m) - 1) ≤ R * Real.log 2 := by
    have := h4
    nlinarith
  have e : 2 * (Real.log (2 * (m : ℝ)) / Real.log 2) - 2 / Real.log 2
      = (2 * (Real.log (2 * m) - 1)) / Real.log 2 := by field_simp
  rw [e, div_le_iff₀ hl2]
  exact h5

theorem OMA.solution : type_of% @OMA.S_mo_92176.main :=
  ⟨OMA.x197w5_part1, OMA.x197w5_part2, OMA.x197w5_part3⟩
