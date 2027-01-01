import OMAStatements.S_mo_489405_c2

open OMA.S_mo_489405_c2

theorem OMA.solution : type_of% @OMA.S_mo_489405_c2.main := by
  intro I P _ _ hI hp hω
  constructor
  · intro hc f hd
    have prefixGLB (i : I) :
        ∃ u, (∀ j, j ≤ i → u ≤ f j) ∧
             ∀ z, (∀ j, j ≤ i → z ≤ f j) → z ≤ u := by
      obtain ⟨e, he⟩ := (hI.2.2 i).exists_eq_range ⟨i, le_rfl⟩
      have inSeg (n : ℕ) : e n ≤ i := by
        change e n ∈ {j : I | j ≤ i}
        rw [he]
        exact ⟨n, rfl⟩
      have occurs (j : I) (hj : j ≤ i) : ∃ n, e n = j := by
        change j ∈ {j : I | j ≤ i} at hj
        rw [he] at hj
        exact hj
      have finiteGLB (n : ℕ) :
          ∃ u, (∀ m, m ≤ n → u ≤ f (e m)) ∧
               (∀ z, (∀ m, m ≤ n → z ≤ f (e m)) → z ≤ u) ∧
               ∃ k, f k ≤ u := by
        induction n with
        | zero =>
          refine ⟨f (e 0), ?_, fun _ hz => hz 0 le_rfl, e 0, le_rfl⟩
          intro m hm
          rw [Nat.eq_zero_of_le_zero hm]
        | succ n ih =>
          obtain ⟨v, hv, hvmax, k, hk⟩ := ih
          obtain ⟨l, hl, hlast⟩ := hd k (e (n+1))
          obtain ⟨u, hu, hut, humax⟩ :=
            hp v (f (e (n+1))) ⟨f l, le_trans hl hk, hlast⟩
          refine ⟨u, ?_, ?_, l, humax _ (le_trans hl hk) hlast⟩
          · intro m hm
            by_cases heq : m = n+1
            · rw [heq]
              exact hut
            · exact le_trans hu (hv m (by omega))
          · intro z hz
            exact humax z (hvmax z fun m hm => hz m (by omega)) (hz _ le_rfl)
      let g := fun n => Classical.choose (finiteGLB n)
      have hg (n) := Classical.choose_spec (finiteGLB n)
      have hanti : Antitone g := by
        intro n m hnm
        exact (hg n).2.1 _ fun l hl => (hg m).1 l (le_trans hl hnm)
      obtain ⟨u, hu, humax⟩ := hω g hanti
      refine ⟨u, ?_, ?_⟩
      · intro j hj
        obtain ⟨n, hn⟩ := occurs j hj
        rw [← hn]
        exact le_trans (hu n) ((hg n).1 n le_rfl)
      · intro z hz
        exact humax z fun n => (hg n).2.1 z fun m _ => hz (e m) (inSeg m)
    let g := fun i => Classical.choose (prefixGLB i)
    have hg (i) := Classical.choose_spec (prefixGLB i)
    have hanti : Antitone g := by
      intro i j hij
      exact (hg i).2 _ fun k hk => (hg j).1 k (le_trans hk hij)
    obtain ⟨q, hq⟩ := hc g hanti
    exact ⟨q, fun i => le_trans (hq i) ((hg i).1 i le_rfl)⟩
  · intro hd f hf
    apply hd f
    intro i j
    rcases le_total i j with h|h
    · exact ⟨j, hf h, le_rfl⟩
    · exact ⟨i, le_rfl, hf h⟩
