import OMAStatements.S_arxiv_2010_05596_c2

open OMA.S_arxiv_2010_05596_c2

private theorem separate (S : Finset ℂ) (W : ℂ → ℂ)
    (hne : ∀ u ∈ S, u ≠ 0)
    (h : ∀ n < S.card, ∑ u ∈ S, W u * u ^ (n+1) = 0) :
    ∀ u ∈ S, W u = 0 := by
  classical
  induction S using Finset.induction_on generalizing W with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    have hh (n : ℕ) (hn : n < S.card + 1) :
        a ^ (n+1) * W a + ∑ u ∈ S, W u * u ^ (n+1) = 0 := by
      rw [mul_comm]
      simpa only [Finset.sum_insert ha] using h n hn
    have sub : ∀ u ∈ S, W u * (u - a) = 0 := by
      refine ih (fun u => W u * (u-a))
        (fun u hu => hne u (Finset.mem_insert_of_mem hu)) ?_
      intro n hn
      calc
        _ = (∑ u ∈ S, W u * u ^ (n+1+1)) -
              a * ∑ u ∈ S, W u * u ^ (n+1) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro u _
            ring
        _ = 0 := by
            rw [eq_neg_of_add_eq_zero_right (hh (n+1) (by omega)),
                eq_neg_of_add_eq_zero_right (hh n (by omega))]
            ring
    have rest : ∀ u ∈ S, W u = 0 := by
      intro u hu
      exact (mul_eq_zero.mp (sub u hu)).resolve_right
        (sub_ne_zero.mpr (fun e => ha (e ▸ hu)))
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · have z := hh 0 (by omega)
      rw [Finset.sum_eq_zero (fun v hv => by rw [rest v hv, zero_mul]), add_zero,
        pow_one] at z
      exact (mul_eq_zero.mp z).resolve_left (hne _ (Finset.mem_insert_self _ _))
    · exact rest u hu

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_05596_c2.main := by
  classical
  intro b t S Ω C ht hz hc
  have goalSum (n : ℕ) :
      ∑ u ∈ S, indexAt b t u * u ^ (n+1) = (if b then 1 else 0) * t ^ (n+1) := by
    rw [Finset.sum_eq_single_of_mem t ht]
    · simp [indexAt]
    · intro u _ hne
      simp [indexAt, hne]
  constructor
  · intro check
    have hΩ : ∀ u ∈ S, Ω u = indexAt b t u := by
      have van : ∀ n < S.card, ∑ u ∈ S, (Ω u - indexAt b t u) * u ^ (n+1) = 0 := by
        intro n hn
        simp only [sub_mul, Finset.sum_sub_distrib, goalSum]
        exact sub_eq_zero.mpr (mul_left_cancel₀ (hc n) (check n hn))
      intro u hu
      exact sub_eq_zero.mp (separate S (fun v => Ω v - indexAt b t v) hz van u hu)
    refine ⟨hΩ, fun n => ?_⟩
    unfold energyTest
    rw [← goalSum]
    congr 1
    exact Finset.sum_congr rfl (fun u hu => by rw [hΩ u hu])
  · exact fun h n _ => h.2 n
