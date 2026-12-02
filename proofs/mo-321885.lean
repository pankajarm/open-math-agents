import OMAStatements.S_mo_321885
import Mathlib

namespace OMA.W222
open OMA.S_mo_321885 MeasureTheory Set Topology
open scoped ENNReal

def Q (G : Set Square) : Prop :=
  IsOpen G ∧ ∀ O : Set Square, IsOpen O → 0 < volume O → 0 < volume (O ∩ G)

theorem Q_preimage (T : Square → Square) (B B' : Set Square) (hT : IsEmbedding T)
    (hscale : volume.map T = (2 : ℝ≥0∞) • volume.restrict B)
    (hB'o : IsOpen B') (hsub : B' ⊆ B) (hnull : volume (B \ B') = 0) (G : Set Square)
    (hG : Q G) : Q (T ⁻¹' G) := by
  refine ⟨hG.1.preimage hT.continuous, ?_⟩
  intro V hV hVpos
  obtain ⟨O, hO, rfl⟩ := hT.isInducing.isOpen_iff.mp hV
  have hmeas : Measurable T := hT.continuous.measurable
  have key : ∀ W : Set Square, IsOpen W → volume (T ⁻¹' W) = 2 * volume (W ∩ B) := by
    intro W hW
    rw [← Measure.map_apply hmeas hW.measurableSet, hscale, Measure.smul_apply,
      Measure.restrict_apply hW.measurableSet, smul_eq_mul]
  rw [← preimage_inter, key _ (hO.inter hG.1)]
  rw [key O hO] at hVpos
  have h1 : 0 < volume (O ∩ B) := by
    rcases eq_or_ne (volume (O ∩ B)) 0 with h | h
    · rw [h, mul_zero] at hVpos; exact absurd hVpos (lt_irrefl _)
    · exact pos_iff_ne_zero.mpr h
  have h2 : 0 < volume (O ∩ B') := by
    have : volume (O ∩ B) ≤ volume (O ∩ B') + volume (B \ B') := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      rintro x ⟨hxO, hxB⟩
      by_cases hx : x ∈ B'
      · left; exact ⟨hxO, hx⟩
      · right; exact ⟨hxB, hx⟩
    rw [hnull, add_zero] at this
    exact lt_of_lt_of_le h1 this
  have h3 := hG.2 (O ∩ B') (hO.inter hB'o) h2
  have h4 : volume (O ∩ B' ∩ G) ≤ volume (O ∩ G ∩ B) :=
    measure_mono (fun x hx => ⟨⟨hx.1.1, hx.2⟩, hsub hx.1.2⟩)
  have h5 := lt_of_lt_of_le h3 h4
  exact ENNReal.mul_pos (by norm_num) h5.ne'

theorem Q_inter (G₁ G₂ : Set Square) (h₁ : Q G₁) (h₂ : Q G₂) : Q (G₁ ∩ G₂) := by
  refine ⟨h₁.1.inter h₂.1, ?_⟩
  intro O hO hpos
  have := h₂.2 (O ∩ G₁) (hO.inter h₁.1) (h₁.2 O hO hpos)
  rwa [inter_assoc] at this

theorem split_facts {A : Set Square} {L R : Square → Square} (h : Split A L R) :
    IsOpen A ∧ volume (closure A ∩ Aᶜ) = 0 := by
  have hc : IsClosed Aᶜ := by
    rw [← h.rightRange]; exact (isCompact_range h.rightEmbedding.continuous).isClosed
  have hA : IsOpen A := isClosed_compl_iff.mp hc
  refine ⟨hA, ?_⟩
  have h1 : volume (closure A ∪ Aᶜ) + volume (closure A ∩ Aᶜ) = volume (closure A) + volume Aᶜ :=
    measure_union_add_inter _ hc.measurableSet
  have hu : closure A ∪ Aᶜ = univ := by
    rw [eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ A
    · left; exact subset_closure hx
    · right; exact hx
  have h2 : volume Aᶜ = 1 / 2 := by
    have := h.rightArea
    rwa [hc.closure_eq] at this
  rw [hu, h.leftArea, h2, measure_univ, ENNReal.add_halves] at h1
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (h1.trans (add_zero 1).symm)

theorem Q_step {A : Set Square} {L R : Square → Square} (h : Split A L R) (G : Set Square)
    (hG : Q G) : Q (L ⁻¹' G ∩ R ⁻¹' G) := by
  obtain ⟨hA, hnull⟩ := split_facts h
  apply Q_inter
  · refine Q_preimage L (closure A) A h.leftEmbedding h.leftScale hA subset_closure ?_ G hG
    rw [sdiff_eq]; exact hnull
  · refine Q_preimage R Aᶜ (closure A)ᶜ h.rightEmbedding h.rightScale isClosed_closure.isOpen_compl
      (compl_subset_compl.mpr subset_closure) ?_ G hG
    rw [sdiff_eq, compl_compl, inter_comm]; exact hnull

def Gs (L R : ℕ → Square → Square) (U : Set Square) : ℕ → Set Square
  | 0 => U
  | n + 1 => L n ⁻¹' Gs L R U n ∩ R n ⁻¹' Gs L R U n

theorem iter_zero (L R : ℕ → Square → Square) (U : Set Square) (f : Square → ℝ)
    (hf : ∀ x ∈ U, f x = 0) : ∀ n x, x ∈ Gs L R U n → iter L R f n x = 0 := by
  intro n
  induction n with
  | zero => intro x hx; exact hf x hx
  | succ n ih =>
    intro x hx
    show (iter L R f n (L n x) + iter L R f n (R n x)) / 2 = 0
    rw [ih _ hx.1, ih _ hx.2]; norm_num

theorem I_apply (s : Set unitInterval) :
    (volume : Measure unitInterval) s = (volume : Measure ℝ) (Subtype.val '' s) := by
  rw [unitInterval.volume_def]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply _ _

theorem I_null : NullSingletonClass (volume : Measure unitInterval) :=
  ⟨fun a => by rw [I_apply, image_singleton]; exact measure_singleton _⟩

theorem I_pos : (volume : Measure unitInterval).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x, hx⟩ := hne
  have hx' : (x : ℝ) ∈ O := hx
  have hcl : (x : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]; exact x.2
  have hne2 : (O ∩ Ioo (0 : ℝ) 1).Nonempty := mem_closure_iff.mp hcl O hO hx'
  have hpos : 0 < (volume : Measure ℝ) (O ∩ Ioo (0 : ℝ) 1) :=
    (hO.inter isOpen_Ioo).measure_pos volume hne2
  rw [I_apply]
  refine (lt_of_lt_of_le hpos (measure_mono ?_)).ne'
  rintro y ⟨hyO, hy⟩
  exact ⟨⟨y, ⟨hy.1.le, hy.2.le⟩⟩, hyO, rfl⟩

theorem exists_U : ∃ U : Set Square, IsOpen U ∧ Dense U ∧ volume U < 1 := by
  have := I_null
  have h2 : NullSingletonClass (volume : Measure Square) :=
    Measure.prod.instNullSingletonClass_fst
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense Square
  have h0 : volume S = 0 := hSc.measure_zero volume
  obtain ⟨U, hSU, hU, hlt⟩ := S.exists_isOpen_lt_of_lt 1 (by rw [h0]; exact one_pos)
  exact ⟨U, hU, hSd.mono hSU, hlt⟩

theorem aux : ¬ (∀ f : Square → ℝ, AEMeasurable f volume → (∀ x, 0 ≤ f x) → (∃ M : ℝ, ∀ x, f x ≤ M) →
      (∫ x, f x) = 1 → ∃ (A : ℕ → Set Square) (L R : ℕ → Square → Square),
      (∀ n, Split (A n) (L n) (R n)) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ᵐ x ∂volume, |iter L R f n x - 1| < ε) := by
  intro hmain
  have := I_pos
  obtain ⟨U, hU, hUd, hUlt⟩ := exists_U
  have hQU : Q U := by
    refine ⟨hU, ?_⟩
    intro O hO hpos
    have hne : O.Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty] at hcon
      rw [hcon, measure_empty] at hpos
      exact lt_irrefl _ hpos
    exact (hO.inter hU).measure_pos volume (hUd.inter_open_nonempty O hO hne)
  have hUc : 0 < volume Uᶜ := by
    rw [prob_compl_eq_one_sub hU.measurableSet]
    exact tsub_pos_of_lt hUlt
  have hreal : 0 < volume.real Uᶜ := ENNReal.toReal_pos hUc.ne' (measure_ne_top _ _)
  let c : ℝ := (volume.real Uᶜ)⁻¹
  have hc : 0 < c := inv_pos.mpr hreal
  let f : Square → ℝ := Uᶜ.indicator (fun _ => c)
  have hfU : ∀ x ∈ U, f x = 0 := fun x hx => indicator_of_notMem (fun h : x ∈ Uᶜ => h hx) _
  obtain ⟨A, L, R, hsplit, hconv⟩ := hmain f
    ((measurable_const.indicator hU.measurableSet.compl).aemeasurable)
    (fun x => indicator_nonneg (fun _ _ => hc.le) x)
    ⟨c, fun x => by
      by_cases hx : x ∈ Uᶜ
      · simp [f, indicator_of_mem hx]
      · simp [f, indicator_of_notMem hx, hc.le]⟩
    (by
      show ∫ x, Uᶜ.indicator (fun _ => c) x = 1
      rw [integral_indicator_const c hU.measurableSet.compl, smul_eq_mul]
      exact mul_inv_cancel₀ hreal.ne')
  obtain ⟨N, hN⟩ := hconv (1 / 2) (by norm_num)
  have hae := hN N le_rfl
  have hQ : ∀ n, Q (Gs L R U n) := by
    intro n
    induction n with
    | zero => exact hQU
    | succ n ih => exact Q_step (hsplit n) _ ih
  have hpos : 0 < volume (Gs L R U N) := by
    have := (hQ N).2 univ isOpen_univ (by rw [measure_univ]; exact one_pos)
    rwa [univ_inter] at this
  rw [ae_iff] at hae
  have hsub : Gs L R U N ⊆ {a | ¬ |iter L R f N a - 1| < 1 / 2} := by
    intro x hx
    show ¬ |iter L R f N x - 1| < 1 / 2
    rw [iter_zero L R U f hfU N x hx]
    norm_num
  exact absurd (measure_mono_null hsub hae) hpos.ne'

end OMA.W222

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321885.main) := OMA.W222.aux
