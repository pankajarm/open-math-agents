import OMAStatements.S_mo_215388_c2
import Mathlib

namespace Mo215388c2

open OMA.S_mo_215388_c2 Topology

lemma isOpen_iff' {s : Set TwoOrigins} :
    IsOpen s ↔ IsOpen (chart₁ ⁻¹' s) ∧ IsOpen (chart₂ ⁻¹' s) := Iff.rfl

lemma cont₁ : Continuous chart₁ := continuous_iff_coinduced_le.2 le_sup_left

lemma cont₂ : Continuous chart₂ := continuous_iff_coinduced_le.2 le_sup_right

/-- The retraction forgetting which origin a point is. -/
def retr (p : TwoOrigins) : ℝ := Option.getD (p : Option ℝ) 0

lemma retr_chart₁ (y : ℝ) : retr (chart₁ y) = y := rfl

lemma retr_chart₂ (y : ℝ) : retr (chart₂ y) = y := by
  by_cases h : y = 0
  · subst h; simp [retr, chart₂]
  · simp [retr, chart₂, h]

lemma retr_cont : Continuous retr := by
  refine ⟨fun V hV => ?_⟩
  refine isOpen_iff'.2 ⟨?_, ?_⟩
  · have : chart₁ ⁻¹' (retr ⁻¹' V) = V := by
      ext y; simp [retr_chart₁]
    rw [this]; exact hV
  · have : chart₂ ⁻¹' (retr ⁻¹' V) = V := by
      ext y; simp [retr_chart₂]
    rw [this]; exact hV

lemma emb₁ : IsEmbedding chart₁ :=
  Function.LeftInverse.isEmbedding (f := retr) retr_chart₁ retr_cont cont₁

lemma emb₂ : IsEmbedding chart₂ :=
  Function.LeftInverse.isEmbedding (f := retr) retr_chart₂ retr_cont cont₂

lemma chart₂_ne (y : ℝ) (hy : y ≠ 0) : chart₂ y = chart₁ y := by
  show (if y = 0 then (none : Option ℝ) else some y) = some y
  rw [if_neg hy]

lemma chart₂_zero : chart₂ 0 = (none : Option ℝ) := by
  show (if (0 : ℝ) = 0 then (none : Option ℝ) else some 0) = none
  rw [if_pos rfl]

lemma open_range₁ : IsOpen (Set.range chart₁) := by
  refine isOpen_iff'.2 ⟨?_, ?_⟩
  · have : chart₁ ⁻¹' Set.range chart₁ = Set.univ := by ext y; simp
    rw [this]; exact isOpen_univ
  · have : chart₂ ⁻¹' Set.range chart₁ = {y | y ≠ 0} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz⟩ h
        subst h
        simp [chart₂, chart₁] at hz
      · intro h; exact ⟨y, (chart₂_ne y h).symm⟩
    rw [this]; exact isOpen_ne

lemma open_range₂ : IsOpen (Set.range chart₂) := by
  refine isOpen_iff'.2 ⟨?_, ?_⟩
  · have : chart₁ ⁻¹' Set.range chart₂ = {y | y ≠ 0} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz⟩ h
        subst h
        by_cases hz0 : z = 0
        · simp [chart₂, chart₁, hz0] at hz
        · simp [chart₂, chart₁, hz0] at hz
          exact hz0 (Option.some.inj hz)
      · intro h; exact ⟨y, chart₂_ne y h⟩
    rw [this]; exact isOpen_ne
  · have : chart₂ ⁻¹' Set.range chart₂ = Set.univ := by ext y; simp
    rw [this]; exact isOpen_univ

lemma origins_ne : chart₁ 0 ≠ chart₂ 0 := by
  intro h
  rw [chart₂_zero] at h
  exact Option.some_ne_none (0 : ℝ) h

lemma chart₂_zero_not_mem : chart₂ 0 ∉ Set.range chart₁ := by
  rintro ⟨z, hz⟩
  simp [chart₁, chart₂] at hz

lemma chart₁_zero_not_mem : chart₁ 0 ∉ Set.range chart₂ := by
  rintro ⟨z, hz⟩
  by_cases hz0 : z = 0
  · simp [chart₁, chart₂, hz0] at hz
  · simp [chart₁, chart₂, hz0] at hz
    exact hz0 (Option.some.inj hz)

lemma same_value (f : TwoOrigins → ℝ) (hf : Continuous f) : f (chart₁ 0) = f (chart₂ 0) := by
  have h := (hf.comp cont₁).ext_on (dense_compl_singleton (0 : ℝ)) (hf.comp cont₂)
    (fun y hy => by
      have : y ≠ 0 := hy
      simp [Function.comp, chart₂_ne y this])
  exact (congrFun h 0)

lemma no_partition : ¬ ∃ f₁ f₂ : TwoOrigins → ℝ, Continuous f₁ ∧ Continuous f₂ ∧
    tsupport f₁ ⊆ Set.range chart₁ ∧ tsupport f₂ ⊆ Set.range chart₂ ∧
    ∀ x, f₁ x + f₂ x = 1 := by
  rintro ⟨f₁, f₂, h₁, h₂, s₁, s₂, hsum⟩
  have a : f₁ (chart₂ 0) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => chart₂_zero_not_mem (s₁ h))
  have b : f₂ (chart₁ 0) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => chart₁_zero_not_mem (s₂ h))
  have c := same_value f₁ h₁
  have d := hsum (chart₁ 0)
  rw [c, a, b] at d
  norm_num at d

lemma locEuclid (x : TwoOrigins) :
    ∃ U : Set TwoOrigins, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ℝ) := by
  cases x with
  | none =>
    exact ⟨Set.range chart₂, open_range₂, ⟨0, chart₂_zero⟩, ⟨emb₂.toHomeomorph.symm⟩⟩
  | some y =>
    exact ⟨Set.range chart₁, open_range₁, ⟨y, rfl⟩, ⟨emb₁.toHomeomorph.symm⟩⟩

/-- An uncountable discrete index set. -/
def Idx : Type := ℝ

instance : TopologicalSpace Idx := ⊥

instance : DiscreteTopology Idx := ⟨rfl⟩

lemma idx_uncountable : ¬ Countable Idx := by
  intro h
  exact Cardinal.not_countable_real (Set.countable_univ_iff.2 h)

lemma union_paracompact : ParacompactSpace (ℝ × Idx) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (ℝ × Idx)
  infer_instance

lemma union_locEuclid (p : ℝ × Idx) :
    ∃ U : Set (ℝ × Idx), IsOpen U ∧ p ∈ U ∧ Nonempty (U ≃ₜ ℝ) := by
  have e : IsEmbedding (fun x : ℝ => (x, p.2)) := isEmbedding_prodMkLeft p.2
  have hr : Set.range (fun x : ℝ => (x, p.2)) = Set.univ ×ˢ {p.2} := by
    ext q; simp [Prod.ext_iff, eq_comm]
  refine ⟨Set.range (fun x : ℝ => (x, p.2)), ?_, ⟨p.1, rfl⟩, ⟨e.toHomeomorph.symm⟩⟩
  rw [hr]
  exact isOpen_univ.prod (isOpen_discrete _)

lemma union_not_sc : ¬ SecondCountableTopology (ℝ × Idx) := by
  intro h
  apply idx_uncountable
  refine Pairwise.countable_of_isOpen_disjoint (s := fun d : Idx => (Set.univ : Set ℝ) ×ˢ {d})
    ?_ (fun d => isOpen_univ.prod (isOpen_discrete _)) (fun d => ⟨(0, d), by simp⟩)
  intro d e hde
  rw [Function.onFun, Set.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] at h1 h2
  exact hde (h1.symm.trans h2)

end Mo215388c2

open Mo215388c2 in
theorem OMA.solution : type_of% @OMA.S_mo_215388_c2.main := by
  refine ⟨locEuclid, origins_ne, same_value, no_partition, ?_⟩
  exact ⟨ℝ × Idx, inferInstance, inferInstance, union_paracompact, union_locEuclid, union_not_sc⟩
