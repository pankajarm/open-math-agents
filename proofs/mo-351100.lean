import OMAStatements.S_mo_351100
import Mathlib
-- Credit: @pankajarm

namespace OMA.X215w7E

open OMA.S_mo_351100

theorem beta_unit (S : Type) [TopologicalSpace S] (x : S × Set.Ico (0 : ℝ) 1) :
    betaProjSnd S (stoneCechUnit x) = projSnd S x := by
  unfold betaProjSnd
  exact congrFun (stoneCechExtend_extends _) x

theorem beta_cont (S : Type) [TopologicalSpace S] : Continuous (betaProjSnd S) := by
  unfold betaProjSnd
  exact continuous_stoneCechExtend _

theorem fiber_ok :
    ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S],
      (betaProjSnd S) ⁻¹' {⟨(1 : ℝ), by norm_num⟩} =
        (Set.range (stoneCechUnit : S × Set.Ico (0 : ℝ) 1 →
          StoneCech (S × Set.Ico (0 : ℝ) 1)))ᶜ := by
  intro S _ _ _
  ext ξ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_range]
  constructor
  · rintro h ⟨x, rfl⟩
    rw [beta_unit] at h
    have := congrArg Subtype.val h
    simp only [projSnd] at this
    exact absurd this (ne_of_lt x.2.2.2)
  · intro hn
    by_contra hne
    apply hn
    set t := (betaProjSnd S ξ).1 with ht
    have ht1 : t < 1 := by
      rcases (betaProjSnd S ξ).2.2.lt_or_eq with h | h
      · exact h
      · exact absurd (Subtype.ext h) hne
    set t' := (t + 1) / 2 with ht'
    have htt : t < t' := by rw [ht']; linarith
    have ht'1 : t' < 1 := by rw [ht']; linarith
    let s : Set (Set.Ico (0 : ℝ) 1) := {y | y.1 ≤ t'}
    have hs : IsCompact s := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      have : Subtype.val '' s = Set.Icc 0 t' := by
        ext y
        simp only [Set.mem_image, Set.mem_Icc, s, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z.2.1, hz⟩
        · rintro ⟨h0, h1⟩
          exact ⟨⟨y, h0, lt_of_le_of_lt h1 ht'1⟩, h1, rfl⟩
      rw [this]
      exact isCompact_Icc
    let A : Set (S × Set.Ico (0 : ℝ) 1) := Set.univ ×ˢ s
    have hA : IsCompact A := isCompact_univ.prod hs
    have hK : IsCompact (stoneCechUnit '' A) := hA.image continuous_stoneCechUnit
    have hKc : IsClosed (stoneCechUnit '' A) := hK.isClosed
    let U : Set (StoneCech (S × Set.Ico (0 : ℝ) 1)) := betaProjSnd S ⁻¹' {z | z.1 < t'}
    have hU : IsOpen U := by
      apply IsOpen.preimage (beta_cont S)
      exact isOpen_lt continuous_subtype_val continuous_const
    have hξ : ξ ∈ U := by
      show (betaProjSnd S ξ).1 < t'
      exact htt
    have h1 := (denseRange_stoneCechUnit).open_subset_closure_inter hU hξ
    have h2 : U ∩ Set.range stoneCechUnit ⊆ stoneCechUnit '' A := by
      rintro _ ⟨hu, ⟨x, rfl⟩⟩
      refine ⟨x, ?_, rfl⟩
      refine ⟨Set.mem_univ _, ?_⟩
      have : (betaProjSnd S (stoneCechUnit x)).1 < t' := hu
      rw [beta_unit] at this
      exact le_of_lt this
    have h3 := closure_minimal h2 hKc h1
    obtain ⟨x, -, hx⟩ := h3
    exact ⟨x, hx⟩

end OMA.X215w7E

theorem OMA.solution : type_of% @OMA.S_mo_351100.main := OMA.X215w7E.fiber_ok
