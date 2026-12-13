import OMAStatements.S_mo_167768
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_167768.main := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun p hp hs => ?_, ?_⟩
  · have hle1 : ∀ i, p i ≤ 1 := by
      intro i
      rw [← hs]
      exact Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i)
    have hS1 : ∑ i, p i ^ 2 ≤ 1 := by
      rw [← hs]
      apply Finset.sum_le_sum
      intro i _
      nlinarith [hp i, hle1 i]
    have hSn : 1 / (n : ℝ) ≤ ∑ i, p i ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := p)
      rw [hs, Finset.card_univ, Fintype.card_fin] at hcs
      rw [div_le_iff₀ hn']
      nlinarith
    have hSpos : 0 < ∑ i, p i ^ 2 := lt_of_lt_of_le (by positivity) hSn
    refine ⟨?_, ?_, ?_⟩
    · unfold OMA.S_mo_167768.renyi2
      have := Real.log_nonpos hSpos.le hS1
      linarith
    · unfold OMA.S_mo_167768.renyi2
      have := Real.log_le_log (by positivity) hSn
      rw [one_div, Real.log_inv] at this
      linarith
    · unfold OMA.S_mo_167768.renyi2 OMA.S_mo_167768.shannon
      have hj := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := Finset.univ) (w := p) (p := p)
        (fun i _ => (hp i).le) hs (fun i _ => hp i)
      simp only [smul_eq_mul] at hj
      have : ∑ i, p i * p i = ∑ i, p i ^ 2 := by
        apply Finset.sum_congr rfl; intro i _; ring
      rw [this] at hj
      linarith
  · unfold OMA.S_mo_167768.renyi2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) * (1 / n) ^ 2 = (n : ℝ)⁻¹ := by field_simp
    rw [this, Real.log_inv, neg_neg]
