import OMAStatements.S_mo_270394
import Mathlib.Tactic

noncomputable def W12filt {n : ℕ} {K : Type} [Field K] (k : ℕ) (T : Finset (Fin n))
    (f : MvPowerSeries (Fin n) K) : MvPowerSeries (Fin n) K :=
  fun m => if (∀ s ∈ T, m s < k) then MvPowerSeries.coeff m f else 0

theorem W12filt_coeff {n : ℕ} {K : Type} [Field K] (k : ℕ) (T : Finset (Fin n))
    (f : MvPowerSeries (Fin n) K) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m (W12filt k T f) =
      if (∀ s ∈ T, m s < k) then MvPowerSeries.coeff m f else 0 := rfl

theorem W12filt_mem {K : Type} [Field K] {n k : ℕ} (I : Ideal (MvPowerSeries (Fin n) K))
    (hX : ∀ i : Fin n, (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ^ k ∈ I)
    (T : Finset (Fin n)) (f : MvPowerSeries (Fin n) K) :
    f - W12filt k T f ∈ I := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have : W12filt k ∅ f = f := by
      ext m; rw [W12filt_coeff]; simp
    rw [this, sub_self]; exact I.zero_mem
  | insert a T ha ih =>
    have key : f - W12filt k (insert a T) f
      = (f - W12filt k T f) + (W12filt k T f - W12filt k (insert a T) f) := by ring
    rw [key]
    refine I.add_mem ih ?_
    have hdvd : (MvPowerSeries.X a : MvPowerSeries (Fin n) K) ^ k ∣
        (W12filt k T f - W12filt k (insert a T) f) := by
      rw [MvPowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, W12filt_coeff, W12filt_coeff]
      by_cases h : ∀ s ∈ T, m s < k
      · have h' : ∀ s ∈ insert a T, m s < k := by
          intro s hs
          rcases Finset.mem_insert.1 hs with rfl | hs
          · exact hm
          · exact h s hs
        rw [if_pos h, if_pos h', sub_self]
      · have h' : ¬ ∀ s ∈ insert a T, m s < k :=
          fun h' => h (fun s hs => h' s (Finset.mem_insert_of_mem hs))
        rw [if_neg h, if_neg h', sub_self]
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]; exact I.mul_mem_right q (hX a)

theorem OMA.solution : type_of% @OMA.S_mo_270394.main := by
  intro K _ n k hk f a ha
  classical
  set I := Ideal.span (Set.range f) with hI
  have hX : ∀ i : Fin n, (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ^ k ∈ I := by
    intro i
    rw [← ha i]
    exact I.sum_mem (fun j _ => I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self j)))
  let e : (Fin n → Fin k) → (Fin n →₀ ℕ) :=
    fun g => Finsupp.equivFunOnFinite.symm (fun i => (g i : ℕ))
  let B : Finset (Fin n →₀ ℕ) := Finset.univ.image e
  have hB : ∀ m, m ∈ B ↔ ∀ s ∈ (Finset.univ : Finset (Fin n)), m s < k := by
    intro m
    constructor
    · intro hm s _
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hm
      simp [e]
    · intro hm
      refine Finset.mem_image.2 ⟨fun i => ⟨m i, hm i (Finset.mem_univ _)⟩, Finset.mem_univ _, ?_⟩
      ext i; simp [e]
  have hsum : ∀ φ : MvPowerSeries (Fin n) K, W12filt k Finset.univ φ =
      ∑ m ∈ B, MvPowerSeries.coeff m φ • MvPowerSeries.monomial m (1 : K) := by
    intro φ
    ext m
    rw [W12filt_coeff, map_sum]
    simp only [map_smul, MvPowerSeries.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases h : m ∈ B
    · rw [if_pos h, if_pos ((hB m).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hB m).2 h'))]
  refine ⟨⟨B.image (fun m => Ideal.Quotient.mk I (MvPowerSeries.monomial m (1 : K))), ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : Ideal.Quotient.mk I g = Ideal.Quotient.mk I (W12filt k Finset.univ g) := by
    rw [Ideal.Quotient.eq]; exact W12filt_mem I hX _ g
  rw [h1, hsum, ← Ideal.Quotient.mkₐ_eq_mk K, map_sum]
  refine Submodule.sum_mem _ (fun m hm => ?_)
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp only [Finset.coe_image]
  exact ⟨m, hm, by rw [Ideal.Quotient.mkₐ_eq_mk]⟩
