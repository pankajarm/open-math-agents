import OMAStatements.S_mo_268857
import Mathlib

theorem OMA.W296_268857_exp (X : Type*) [TopologicalSpace X] [IrreducibleSpace X] :
    OMA.S_mo_268857.HausdorffExponentials X := by
  intro Y _ _
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  refine ⟨⟨fun p => p.1, continuous_fst⟩, ?_⟩
  intro Z _ f
  have hconst : ∀ z x, f (z, x) = f (z, x0) := by
    intro z x
    by_contra hne
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hne
    have hc : Continuous (fun x' => f (z, x')) := f.continuous.comp (Continuous.prodMk_right z)
    have h1 : IsOpen ((fun x' => f (z, x')) ⁻¹' U) := hU.preimage hc
    have h2 : IsOpen ((fun x' => f (z, x')) ⁻¹' V) := hV.preimage hc
    obtain ⟨w, hw1, hw2⟩ := nonempty_preirreducible_inter h1 h2 ⟨x, hxU⟩ ⟨x0, hxV⟩
    exact Set.disjoint_left.mp hUV hw1 hw2
  refine ⟨⟨fun z => f (z, x0), f.continuous.comp (Continuous.prodMk_left x0)⟩, ?_, ?_⟩
  · intro z x
    exact (hconst z x).symm
  · intro g hg
    ext z
    exact (hg z x0)

theorem OMA.W296_268857_open {s : Set ℝ} (hs : @IsOpen ℝ (OMA.S_mo_268857.cocountable ℝ) s)
    {a : ℝ} (ha : a ∈ s) : sᶜ.Countable := by
  rcases hs with h | h
  · rw [h] at ha; exact absurd ha (Set.notMem_empty a)
  · exact h

theorem OMA.W296_268857_irr : @IrreducibleSpace ℝ (OMA.S_mo_268857.cocountable ℝ) := by
  letI := OMA.S_mo_268857.cocountable ℝ
  rw [irreducibleSpace_def]
  refine ⟨Set.univ_nonempty, ?_⟩
  rintro u v hu hv ⟨a, -, ha⟩ ⟨b, -, hb⟩
  have hu' := OMA.W296_268857_open hu ha
  have hv' := OMA.W296_268857_open hv hb
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  apply Cardinal.not_countable_real
  have : (Set.univ : Set ℝ) ⊆ uᶜ ∪ vᶜ := by
    intro x _
    by_contra hx
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hx
    have : x ∈ (⊤ : Set ℝ) ∩ (u ∩ v) := ⟨trivial, hx.1, hx.2⟩
    rw [hne] at this
    exact this
  exact (hu'.union hv').mono this

theorem OMA.W296_268857_ncc : ¬ @OMA.S_mo_268857.CoreCompact ℝ (OMA.S_mo_268857.cocountable ℝ) := by
  intro h
  obtain ⟨V, hV, h0V, hW⟩ := h Set.univ (Or.inr (by simp)) 0 trivial
  have hVc := OMA.W296_268857_open hV h0V
  have hVinf : V.Infinite := by
    intro hfin
    apply Cardinal.not_countable_real
    have : (Set.univ : Set ℝ) = V ∪ Vᶜ := by simp
    rw [this]
    exact hfin.countable.union hVc
  let c : ℕ ↪ V := hVinf.natEmbedding
  let W : ℕ → Set ℝ := fun n => {x | ∀ m, n ≤ m → x ≠ (c m : ℝ)}
  have hcinj : ∀ m m', (c m : ℝ) = c m' → m = m' := by
    intro m m' h
    exact c.injective (Subtype.ext h)
  have hdir : Directed (· ⊆ ·) W := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · intro x hx m hm; exact hx m (le_trans (le_max_left _ _) hm)
    · intro x hx m hm; exact hx m (le_trans (le_max_right _ _) hm)
  have hop : ∀ n, @IsOpen ℝ (OMA.S_mo_268857.cocountable ℝ) (W n) := by
    intro n
    right
    have : (W n)ᶜ ⊆ Set.range (fun m : ℕ => (c m : ℝ)) := by
      intro x hx
      simp only [W, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hx
      obtain ⟨m, -, hm⟩ := hx
      exact ⟨m, hm.symm⟩
    exact (Set.countable_range _).mono this
  have hcov : (Set.univ : Set ℝ) ⊆ ⋃ n, W n := by
    intro x _
    simp only [Set.mem_iUnion]
    by_cases hx : ∃ m, x = (c m : ℝ)
    · obtain ⟨m, hm⟩ := hx
      refine ⟨m + 1, ?_⟩
      intro m' hm' h'
      have := hcinj m m' (hm.symm.trans h')
      omega
    · push_neg at hx
      exact ⟨0, fun m _ => hx m⟩
  obtain ⟨n, hn⟩ := hW ℕ W hdir hop hcov
  have : ((c n : ℝ)) ∈ W n := hn (c n).2
  exact this n le_rfl rfl

theorem OMA.solution : type_of% @OMA.S_mo_268857.main := by
  refine ⟨fun X _ _ => OMA.W296_268857_exp X, ?_, OMA.W296_268857_ncc⟩
  exact @OMA.W296_268857_exp ℝ (OMA.S_mo_268857.cocountable ℝ) OMA.W296_268857_irr
