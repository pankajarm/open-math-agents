import OMAStatements.S_mo_486425
import Mathlib
-- Credit: @pankajarm

open Filter OMA.S_mo_486425

theorem x201_edge_part1 (N K k : ℕ) (hKN : K < N) (M : ℝ) (lam : Fin N → ℝ)
    (f : (Fin k → ℝ) → ℝ) (hlam : Antitone lam)
    (hf : ∀ x : Fin k → ℝ, (∃ r : Fin k, x r < -M) → f x = 0)
    (hK : lam ⟨K, hKN⟩ < -M) :
    kPointSum lam f = topKPointSum K lam f := by
  unfold kPointSum topKPointSum
  symm
  apply Finset.sum_subset
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact hτ.1
  · intro τ hτ hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall,
      not_lt] at hτ hn
    obtain ⟨r, hr⟩ := hn hτ
    apply hf
    refine ⟨r, lt_of_le_of_lt ?_ hK⟩
    apply hlam
    show K ≤ (τ r).val
    exact hr

theorem x201_edge_part2 (E_full : ℕ → ℝ) (E_trunc : ℕ → ℕ → ℝ) (L_trunc : ℕ → ℝ) (L : ℝ)
    (h1 : ∀ K : ℕ, Tendsto (fun n => E_trunc K n) atTop (nhds (L_trunc K)))
    (h2 : Tendsto L_trunc atTop (nhds L))
    (h3 : ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ n : ℕ, |E_full n - E_trunc K n| ≤ ε) :
    Tendsto E_full atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨K₀, hK₀⟩ := h3 (ε / 3) he3
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.1 h2) (ε / 3) he3
  set K := max K₀ K₁ with hKdef
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 (h1 K)) (ε / 3) he3
  refine ⟨N₀, fun n hn => ?_⟩
  have a1 := hK₀ K (le_max_left _ _) n
  have a2 := hN₀ n hn
  have a3 := hK₁ K (le_max_right _ _)
  rw [Real.dist_eq] at a2 a3 ⊢
  calc |E_full n - L| = |(E_full n - E_trunc K n) + (E_trunc K n - L_trunc K)
        + (L_trunc K - L)| := by ring_nf
    _ ≤ |E_full n - E_trunc K n| + |E_trunc K n - L_trunc K| + |L_trunc K - L| :=
        abs_add_three _ _ _
    _ < ε := by linarith

theorem OMA.solution : type_of% @OMA.S_mo_486425.main :=
  ⟨fun N K k hKN M lam f hlam hf hK => x201_edge_part1 N K k hKN M lam f hlam hf hK,
   fun E_full E_trunc L_trunc L h1 h2 h3 => x201_edge_part2 E_full E_trunc L_trunc L h1 h2 h3⟩
