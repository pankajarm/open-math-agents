import OMAStatements.S_mo_501512
import Mathlib

theorem OMA.S288_phi (N : ℕ) : Continuous (fun p : OnePoint ℕ => p.elim N (fun n => min n N)) := by
  rw [continuous_discrete_rng]
  intro k
  by_cases hk : (OnePoint.infty : OnePoint ℕ) ∈ (fun p : OnePoint ℕ => p.elim N (fun n => min n N)) ⁻¹' {k}
  · rw [OnePoint.isOpen_iff_of_mem hk]
    have hkN : N = k := hk
    have hsub : ((↑) ⁻¹' ((fun p : OnePoint ℕ => p.elim N (fun n => min n N)) ⁻¹' {k}) : Set ℕ)ᶜ
        ⊆ Set.Iio N := by
      intro n hn
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff] at hn
      by_contra h
      apply hn
      simp only [Set.mem_Iio, not_lt] at h
      show min n N = k
      rw [min_eq_right h, hkN]
    exact ⟨isClosed_discrete _, ((Set.finite_Iio N).subset hsub).isCompact⟩
  · rw [OnePoint.isOpen_iff_of_notMem hk]
    exact isOpen_discrete _

theorem OMA.S288_of {S M : Type*} [TopologicalSpace S] [TopologicalSpace M] [DiscreteTopology M]
    [Zero M] (f : ℕ → S → M) (hc : ∀ n, Continuous (f n)) (N : ℕ)
    (hN : ∀ n, N ≤ n → ∀ s, f n s = 0) : OMA.S_mo_501512.NullSection f := by
  unfold OMA.S_mo_501512.NullSection
  let H : S × ℕ → M := fun q => if q.2 < N then f q.2 q.1 else 0
  have hH : Continuous H := by
    rw [continuous_prod_of_discrete_right]
    intro b
    by_cases hb : b < N
    · simpa [H, hb] using hc b
    · simpa [H, hb] using (continuous_const : Continuous fun _ : S => (0 : M))
  have heq : (fun p : S × OnePoint ℕ => p.2.elim 0 (fun n => f n p.1)) =
      H ∘ (fun p : S × OnePoint ℕ => (p.1, p.2.elim N (fun n => min n N))) := by
    funext ⟨s, p⟩
    induction p using OnePoint.rec with
    | infty => simp [H]
    | coe n =>
      show f n s = H (s, min n N)
      by_cases hn : n < N
      · simp [H, min_eq_left hn.le, hn]
      · simp only [not_lt] at hn
        simp [H, min_eq_right hn, hN n hn s]
  rw [heq]
  exact hH.comp (continuous_fst.prodMk ((OMA.S288_phi N).comp continuous_snd))

theorem OMA.S288_cont {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]
    [Zero M] (f : ℕ → S → M) (h : OMA.S_mo_501512.NullSection f) (n : ℕ) : Continuous (f n) :=
  h.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : S => ((n : ℕ) : OnePoint ℕ)))

theorem OMA.S288_ev {S M : Type*} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace M]
    [DiscreteTopology M] [Zero M] (f : ℕ → S → M) (h : OMA.S_mo_501512.NullSection f) :
    ∃ N, ∀ n, N ≤ n → ∀ s, f n s = 0 := by
  have hopen := (isOpen_discrete ({0} : Set M)).preimage h
  obtain ⟨u, v, -, hv, hsu, htv, huv⟩ := generalized_tube_lemma (isCompact_univ : IsCompact (Set.univ : Set S))
    (isCompact_singleton : IsCompact ({OnePoint.infty} : Set (OnePoint ℕ))) hopen (by
      rintro ⟨s, p⟩ ⟨-, hp⟩
      simp only [Set.mem_singleton_iff] at hp
      subst hp
      rfl)
  have hinf : (OnePoint.infty : OnePoint ℕ) ∈ v := htv rfl
  rw [OnePoint.isOpen_iff_of_mem hinf] at hv
  obtain ⟨B, hB⟩ := hv.2.finite_of_discrete.bddAbove
  refine ⟨B + 1, fun n hn s => ?_⟩
  have hnv : ((n : ℕ) : OnePoint ℕ) ∈ v := by
    by_contra hc
    have : n ∈ (((↑) : ℕ → OnePoint ℕ) ⁻¹' v)ᶜ := hc
    have := hB this
    omega
  have hm : (s, ((n : ℕ) : OnePoint ℕ)) ∈ u ×ˢ v := ⟨hsu (Set.mem_univ s), hnv⟩
  exact huv hm

theorem OMA.solution : type_of% @OMA.S_mo_501512.main := by
  intro R M S _ _ _ _ _ _ _ a x hx
  have : ContinuousAdd M := ⟨continuous_of_discreteTopology⟩
  have : ContinuousConstSMul R M := ⟨fun _ => continuous_of_discreteTopology⟩
  obtain ⟨N, hN⟩ := OMA.S288_ev x hx
  let y : ℕ → S → M := fun n s => ∑ k ∈ Finset.range N, a ^ k • x (n + k) s
  have hyrec : ∀ n s, y n s - a • y (n+1) s = x n s := by
    intro n s
    simp only [y]
    rw [Finset.smul_sum]
    have h2 : ∑ k ∈ Finset.range N, a • a ^ k • x (n + 1 + k) s
        = ∑ k ∈ Finset.range N, a ^ (k + 1) • x (n + (k + 1)) s := by
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_smul, ← pow_succ', show n + 1 + k = n + (k + 1) by omega]
    rw [h2]
    have h3 := Finset.sum_range_succ' (fun k => a ^ k • x (n + k) s) N
    rw [Finset.sum_range_succ, hN (n + N) (by omega), smul_zero, add_zero] at h3
    rw [h3]
    simp
  have hynull : OMA.S_mo_501512.NullSection y := by
    refine OMA.S288_of y (fun n => ?_) N (fun n hn s => ?_)
    · exact continuous_finsetSum _ (fun k _ => (OMA.S288_cont x hx (n + k)).const_smul _)
    · exact Finset.sum_eq_zero (fun k _ => by rw [hN (n + k) (by omega), smul_zero])
  refine ⟨y, ⟨hynull, hyrec⟩, ?_⟩
  rintro y' ⟨hy'null, hy'rec⟩
  obtain ⟨N', hN'⟩ := OMA.S288_ev y' hy'null
  funext n s
  let d : ℕ → M := fun m => y' m s - y m s
  have hd : ∀ m, d m = a • d (m + 1) := by
    intro m
    simp only [d, smul_sub]
    have e1 := hy'rec m s
    have e2 := hyrec m s
    rw [sub_eq_iff_eq_add] at e1 e2
    rw [e1, e2]; abel
  have hdz : ∀ m, max N N' ≤ m → d m = 0 := by
    intro m hm
    simp only [d, hN' m (le_of_max_le_right hm) s, sub_eq_zero]
    exact (Finset.sum_eq_zero (fun k _ => by rw [hN (m + k) (by omega), smul_zero])).symm
  have key : ∀ k m, max N N' ≤ m + k → d m = 0 := by
    intro k
    induction k with
    | zero => intro m hm; exact hdz m hm
    | succ k ih =>
      intro m hm
      rw [hd m, ih (m + 1) (by omega), smul_zero]
  exact sub_eq_zero.mp (key (max N N') n (by omega))

