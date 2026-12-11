import OMAStatements.S_mo_260297
import Mathlib

open Set Filter MeasureTheory MeasureTheory.Measure Topology in
open scoped ENNReal NNReal in
theorem OMA.S_mo_260297.part1 {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (α : ℝ≥0) (K : Set X) (C : ℝ≥0) (m : ℕ → ℕ) (r : ℕ → ℝ≥0∞)
      (U : ∀ n, Fin (m n) → Set X)
      (hr : Tendsto r atTop (𝓝 0))
      (hU : ∀ n i, Metric.ediam (U n i) ≤ r n)
      (hK : ∀ n, K ⊆ ⋃ i, U n i)
      (hm : ∀ n, (m n : ℝ≥0∞) * r n ^ (α : ℝ) ≤ C) :
        hausdorffMeasure (α : ℝ) K ≤ C := by
  refine (hausdorffMeasure_le_liminf_sum (α : ℝ) K r hr U (Eventually.of_forall hU)
    (Eventually.of_forall hK)).trans ?_
  refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
  calc ∑ i, Metric.ediam (U n i) ^ (α : ℝ) ≤ ∑ _i : Fin (m n), r n ^ (α : ℝ) :=
        Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hU n i) α.2
    _ = (m n : ℝ≥0∞) * r n ^ (α : ℝ) := by simp
    _ ≤ C := hm n

noncomputable def OMA.S_mo_260297.seg (c : ℝ) : (Fin 1 → ℝ) → ℝ × ℝ := fun v => (c, v 0)

theorem OMA.S_mo_260297.seg_iso (c : ℝ) : Isometry (OMA.S_mo_260297.seg c) := by
  refine Isometry.of_dist_eq fun v w => ?_
  simp only [OMA.S_mo_260297.seg, Prod.dist_eq, dist_self]
  rw [max_eq_right dist_nonneg]
  refine le_antisymm (dist_le_pi_dist v w 0) ((dist_pi_le_iff dist_nonneg).2 fun i => ?_)
  rw [Fin.fin_one_eq_zero i]

open Set Filter MeasureTheory MeasureTheory.Measure Topology in
open scoped ENNReal NNReal in
theorem OMA.S_mo_260297.part2 :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ dimH K = 1 ∧ hausdorffMeasure 1 K = ⊤ := by
  set A : Set ℝ := insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1)) with hA
  set I : Set (Fin 1 → ℝ) := Icc 0 1 with hI
  have hAc : A.Countable := (countable_range _).insert 0
  have hKeq : A ×ˢ Icc (0 : ℝ) 1 = ⋃ a ∈ A, OMA.S_mo_260297.seg a '' I := by
    ext ⟨a, t⟩
    simp only [mem_prod, mem_iUnion, mem_image, OMA.S_mo_260297.seg, Prod.mk.injEq, exists_prop]
    constructor
    · rintro ⟨ha, ht⟩
      refine ⟨a, ha, fun _ => t, ?_, rfl, rfl⟩
      simpa [hI, Pi.le_def] using ht
    · rintro ⟨b, hb, v, hv, rfl, rfl⟩
      refine ⟨hb, ?_⟩
      exact ⟨hv.1 0, hv.2 0⟩
  have hseg : ∀ c, hausdorffMeasure 1 (OMA.S_mo_260297.seg c '' I) = 1 := by
    intro c
    rw [(OMA.S_mo_260297.seg_iso c).hausdorffMeasure_image (Or.inl zero_le_one)]
    have := (hausdorffMeasure_pi_real (ι := Fin 1))
    simp only [Fintype.card_fin, Nat.cast_one] at this
    rw [this, hI, Real.volume_Icc_pi]
    simp
  have hsegd : ∀ c, dimH (OMA.S_mo_260297.seg c '' I) = 1 := by
    intro c
    rw [(OMA.S_mo_260297.seg_iso c).dimH_image, Real.dimH_of_nonempty_interior]
    · simp
    · refine ⟨fun _ => 1 / 2, mem_interior.2 ⟨univ.pi (fun _ => Ioo (0 : ℝ) 1), ?_,
        isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo, ?_⟩⟩
      · intro v hv
        rw [hI]
        exact ⟨fun i => (hv i (mem_univ i)).1.le, fun i => (hv i (mem_univ i)).2.le⟩
      · intro i _
        norm_num
  refine ⟨A ×ˢ Icc (0 : ℝ) 1, ?_, ?_, ?_⟩
  · exact (tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range).prod isCompact_Icc
  · rw [hKeq, dimH_bUnion hAc]
    apply le_antisymm
    · exact iSup₂_le fun c _ => (hsegd c).le
    · exact (hsegd 0).ge.trans (le_iSup₂ (f := fun c _ => dimH (OMA.S_mo_260297.seg c '' I))
        0 (mem_insert _ _))
  · rw [hKeq, eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ∑' n : ℕ, hausdorffMeasure 1
          (OMA.S_mo_260297.seg (1 / ((n : ℝ) + 1)) '' I) := by
          simp only [hseg]
          exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ = hausdorffMeasure 1 (⋃ n : ℕ, OMA.S_mo_260297.seg (1 / ((n : ℝ) + 1)) '' I) := by
          rw [measure_iUnion]
          · intro i j hij
            rw [Function.onFun, disjoint_iff_forall_ne]
            rintro _ ⟨v, _, rfl⟩ _ ⟨w, _, rfl⟩ h
            have := congrArg Prod.fst h
            simp only [OMA.S_mo_260297.seg] at this
            field_simp at this
            have h2 : (i : ℝ) = j := by linarith
            exact hij (by exact_mod_cast h2)
          · intro n
            exact ((isCompact_Icc.image (OMA.S_mo_260297.seg_iso _).continuous)).isClosed.measurableSet
      _ ≤ _ := by
          apply measure_mono
          intro z hz
          simp only [mem_iUnion] at hz ⊢
          obtain ⟨n, hn⟩ := hz
          exact ⟨_, mem_insert_of_mem _ ⟨n, rfl⟩, hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_260297.main :=
  ⟨fun α K C m r U hr hU hK hm => OMA.S_mo_260297.part1 α K C m r U hr hU hK hm,
    OMA.S_mo_260297.part2⟩
