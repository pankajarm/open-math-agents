import OMAStatements.S_arxiv_2311_12479_c2

open OMA.S_arxiv_2311_12479_c2

/-- A permutation cannot move the entire initial segment strictly below
its final index. -/
private lemma crossing {p : ℕ} (σ : Equiv.Perm (Fin p)) (i : Fin p) :
    ∃ k, k ≤ i ∧ i ≤ σ k := by
  by_contra h
  have bad : (Finset.Iic i).card ≤ (Finset.Iio i).card := by
    apply Finset.card_le_card_of_injOn σ
    · intro k hk
      exact Finset.mem_Iio.mpr (lt_of_not_ge
        (fun hi => h ⟨k, Finset.mem_Iic.mp hk, hi⟩))
    · exact σ.injective.injOn
  rw [Fin.card_Iic, Fin.card_Iio] at bad
  omega

private lemma bounds {n p : ℕ} {a : Fin p → ℕ} {b : ℕ → Fin p → ℕ}
    {c : ℕ → Fin p → ℤ} (h : reflected n a b c)
    (i : Fin p) (j : ℕ) (hj : j ≤ n) :
    c j i ≤ 0 ∧ (c j i = 0 ∨ (j : ℤ) - a i ≤ c j i) := by
  have up (k : ℕ) (hk : k < n) : c k i ≤ c (k+1) i := by
    obtain ⟨σ, hs⟩ := h.2.2 k hk
    have := hs i
    omega
  have down (k : ℕ) (hk : k ≤ n) : c k i ≤ 0 := by
    have hm (l : ℕ) (hl : l ≤ n) (hkl : k ≤ l) : c k i ≤ c l i := by
      induction l with
      | zero =>
        have eq : k = 0 := by omega
        rw [eq]
      | succ l ih =>
        by_cases eq : k = l+1
        · rw [eq]
        exact le_trans (ih (by omega) (by omega)) (up l hl)
    exact le_trans (hm n le_rfl hk) (h.2.1 i)
  refine ⟨down j hj, ?_⟩
  induction j with
  | zero =>
    have := h.1 i
    omega
  | succ j ih =>
    obtain ⟨σ,hs⟩ := h.2.2 j hj
    have h1 := ih (by omega)
    have h2 := hs i
    have h3 := down (j+1) hj
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_12479_c2.main := by
  intro n p a b c ha hb chains h
  have good (i : Fin p) : admissible n (a i) (fun j => b j i) := by
    refine ⟨chains i, ?_⟩
    intro j hj hij
    obtain ⟨σ,hs⟩ := h.2.2 j hj
    obtain ⟨k,hki,hik⟩ := crossing σ i
    have h1 := bounds h k j hj.le
    have h2 := bounds h k (j+1) hj
    have h3 := hs k
    have h4 := ha hki
    have h5 := hb j hj hik
    change b j i = 0
    omega
  refine ⟨good, ?_⟩
  intro FD one linear mul
  have general (s : Finset (Fin p)) :
      FD (fun t z => ∏ i ∈ s, layer n (a i) (fun j => b j i) t z) := by
    induction s using Finset.induction_on with
    | empty => simpa using one
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact mul _ _ (linear _ _ (good i)) ih
  exact general Finset.univ
