import OMAStatements.S_mo_89145
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Finset

noncomputable def OMA.x212w7clamp (x : ℝ) : ℝ := max 0 (min x 1)

noncomputable def OMA.x212w7g (q : ℕ → ℝ × ℝ) (N : ℕ) (t : ℝ) : ℝ × ℝ :=
  q 0 + ∑ j ∈ range N, OMA.x212w7clamp (t - j) • (q (j + 1) - q j)

theorem OMA.x212w7_clamp_lip (a b : ℝ) :
    |OMA.x212w7clamp a - OMA.x212w7clamp b| ≤ |a - b| := by
  unfold OMA.x212w7clamp
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

theorem OMA.x212w7_g_lip (q : ℕ → ℝ × ℝ) (N : ℕ) :
    ∃ K : NNReal, LipschitzWith K (OMA.x212w7g q N) := by
  refine ⟨∑ j ∈ range N, ‖q (j + 1) - q j‖₊, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_sum, coe_nnnorm, dist_eq_norm, OMA.x212w7g]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_smul, norm_smul, mul_comm]
  gcongr
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine (OMA.x212w7_clamp_lip _ _).trans (le_of_eq ?_)
  congr 1; ring

theorem OMA.x212w7_g_stab (q : ℕ → ℝ × ℝ) (t : ℝ) (N : ℕ) (hN : t ≤ N) :
    ∀ j : ℕ, OMA.x212w7g q (N + j) t = OMA.x212w7g q N t := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih, ← add_assoc]
    unfold OMA.x212w7g
    rw [Finset.sum_range_succ]
    have : OMA.x212w7clamp (t - ((N + j : ℕ) : ℝ)) = 0 := by
      unfold OMA.x212w7clamp
      push_cast
      have : t - (N + j) ≤ 0 := by have : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith
      rw [min_eq_left (by linarith)]
      exact max_eq_left this
    rw [this, zero_smul, add_zero]

theorem OMA.x212w7_g_stab' (q : ℕ → ℝ × ℝ) (t : ℝ) (N M : ℕ) (hN : t ≤ N) (hM : N ≤ M) :
    OMA.x212w7g q M t = OMA.x212w7g q N t := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hM
  exact OMA.x212w7_g_stab q t N hN j

theorem OMA.x212w7_g_nat (q : ℕ → ℝ × ℝ) (n : ℕ) : OMA.x212w7g q n n = q n := by
  unfold OMA.x212w7g
  have : ∀ j ∈ range n, OMA.x212w7clamp ((n : ℝ) - j) • (q (j + 1) - q j) = q (j + 1) - q j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : (1 : ℝ) ≤ (n : ℝ) - j := by
      have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
      push_cast at this; linarith
    unfold OMA.x212w7clamp
    rw [min_eq_right h1, max_eq_right zero_le_one, one_smul]
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun j => q j)]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_89145.main := by
  have hdense : Dense (Set.range (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)))) :=
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  have hcount : (Set.range (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)))).Countable :=
    Set.countable_range _
  have hdim : dimH (Set.range (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)))) = 0 :=
    hcount.dimH_zero
  refine ⟨⟨hdense, hdim, fun s hs => ?_⟩, ?_⟩
  · apply hausdorffMeasure_of_dimH_lt
    rw [hdim]; exact_mod_cast hs
  obtain ⟨q, hq⟩ := hcount.exists_eq_range (Set.range_nonempty _)
  let γ : ℝ → ℝ × ℝ := fun t => OMA.x212w7g q (⌈t⌉₊) t
  have hloc : ∀ t0 : ℝ, ∀ t ∈ Set.Iio ((⌈t0⌉₊ : ℝ) + 1),
      γ t = OMA.x212w7g q (⌈t0⌉₊ + 1) t := by
    intro t0 t ht
    have h1 : ⌈t⌉₊ ≤ ⌈t0⌉₊ + 1 := by
      rw [Nat.ceil_le]; push_cast; exact (Set.mem_Iio.1 ht).le
    exact (OMA.x212w7_g_stab' q t _ _ (Nat.le_ceil t) h1).symm
  have hlip : ∀ t0 : ℝ, ∃ C : NNReal, ∃ s ∈ nhds t0, LipschitzOnWith C γ s := by
    intro t0
    obtain ⟨K, hK⟩ := OMA.x212w7_g_lip q (⌈t0⌉₊ + 1)
    refine ⟨K, Set.Iio ((⌈t0⌉₊ : ℝ) + 1), Iio_mem_nhds ?_, ?_⟩
    · have := Nat.le_ceil t0; linarith
    · intro x hx y hy
      rw [hloc t0 x hx, hloc t0 y hy]
      exact hK x y
  have hcont : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro t0
    obtain ⟨C, s, hs, hL⟩ := hlip t0
    exact hL.continuousOn.continuousAt hs
  have hnat : ∀ n : ℕ, γ n = q n := by
    intro n
    show OMA.x212w7g q (⌈(n : ℝ)⌉₊) n = q n
    rw [Nat.ceil_natCast, OMA.x212w7_g_nat]
  have hsub : Set.range q ⊆ Set.range γ := by
    rintro _ ⟨n, rfl⟩; exact ⟨n, hnat n⟩
  have hγd : Dense (Set.range γ) := (hq ▸ hdense).mono hsub
  refine ⟨γ, hcont, hγd, le_antisymm ?_ ?_⟩
  · have := dimH_range_le_of_locally_lipschitzOn hlip
    rwa [Real.dimH_univ] at this
  · -- lower bound via first projection
    have hS : DenseRange (fun t => (γ t).1) :=
      DenseRange.comp (g := Prod.fst) (Prod.fst_surjective.denseRange) hγd continuous_fst
    have hpc : IsPreconnected (Set.range (fun t => (γ t).1)) :=
      isPreconnected_range (continuous_fst.comp hcont)
    obtain ⟨a, ha, ha'⟩ := hS.exists_between (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨b, hb, hb'⟩ := hS.exists_between (show (2 : ℝ) < 3 by norm_num)
    have hI : Set.Icc a b ⊆ Set.range (fun t => (γ t).1) := hpc.Icc_subset ha hb
    have hint : (interior (Set.range (fun t => (γ t).1))).Nonempty := by
      refine ⟨3 / 2, ?_⟩
      have : Set.Ioo a b ⊆ interior (Set.range (fun t => (γ t).1)) :=
        interior_maximal (Set.Ioo_subset_Icc_self.trans hI) isOpen_Ioo
      apply this
      constructor <;> linarith [ha'.1, ha'.2, hb'.1, hb'.2]
    have h1 : dimH (Set.range (fun t => (γ t).1)) = 1 := by
      rw [Real.dimH_of_nonempty_interior hint]; simp
    have h2 : Set.range (fun t => (γ t).1) = Prod.fst '' Set.range γ := by
      rw [← Set.range_comp]; rfl
    rw [← h1, h2]
    exact LipschitzWith.prod_fst.dimH_image_le _
