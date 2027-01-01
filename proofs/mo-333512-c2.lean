import OMAStatements.S_mo_333512_c2
import Mathlib

/-!
Sierpiński's theorem for `ℝ`, via the Baire category theorem. Let `B` be the set of points lying in
no interior `int F j`; `B` is closed and nonempty (else `ℝ` is a disjoint union of the open sets
`int F j`, so one of them is `ℝ`). `B` is Baire and countably covered by the closed `F j ∩ B`, so
some `F i ∩ B` contains `O ∩ B ≠ ∅`, `O` an open ball around `x ∈ B`. As `x ∉ int F i` there is
`y ∈ O \ F i`; between `x` and `y` take the last point `s` of `F i`. The open interval between `s`
and `y` misses `F i` and `B`, so it lies in the union of the `int F j`, hence in one `F k`; its
closure contains `s ∈ F i`, so `k = i`: contradiction. The null part: only countably many members
have positive measure.
-/

open Set

namespace W4_mo_333512

theorem one_piece {ι : Type} (F : ι → Set ℝ) (hd : Pairwise (Function.onFun Disjoint F))
    (S : Set ℝ) (hS : IsPreconnected S) (hne : S.Nonempty)
    (hcov : S ⊆ ⋃ j, interior (F j)) : ∃ k, S ⊆ F k := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov hz)
  refine ⟨k, (hS.subset_left_of_subset_union (u := interior (F k))
    (v := ⋃ j, ⋃ (_ : j ≠ k), interior (F j)) isOpen_interior
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_interior) ?_ ?_ ⟨z, hz, hk⟩).trans
    interior_subset⟩
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨j, hjk, hj⟩ := mem_iUnion₂.mp hx'
    exact disjoint_left.mp (hd hjk) (interior_subset hj) (interior_subset hx)
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hx)
    by_cases h : j = k
    · left; exact h ▸ hj
    · right; exact mem_iUnion₂.mpr ⟨j, h, hj⟩

/-- The final step: an open interval `(p, q)` inside the union of the interiors, missing `F i`,
with an endpoint in `F i`, is impossible. -/
theorem no_gap {ι : Type} (F : ι → Set ℝ) (hc : ∀ i, IsClosed (F i))
    (hd : Pairwise (Function.onFun Disjoint F)) (i : ι) (p q : ℝ) (hpq : p < q)
    (hend : p ∈ F i ∨ q ∈ F i) (hmiss : ∀ z ∈ Ioo p q, z ∉ F i)
    (hcov : Ioo p q ⊆ ⋃ j, interior (F j)) : False := by
  obtain ⟨k, hk⟩ := one_piece F hd (Ioo p q) isPreconnected_Ioo (nonempty_Ioo.mpr hpq) hcov
  have hcl : Icc p q ⊆ F k := by
    rw [← closure_Ioo hpq.ne]
    exact (hc k).closure_subset_iff.mpr hk
  have hki : k = i := by
    by_contra hne
    rcases hend with h | h
    · exact disjoint_left.mp (hd hne) (hcl ⟨le_rfl, hpq.le⟩) h
    · exact disjoint_left.mp (hd hne) (hcl ⟨hpq.le, le_rfl⟩) h
  subst hki
  obtain ⟨z, hz⟩ := nonempty_Ioo.mpr hpq
  exact hmiss z hz (hk hz)

theorem sierpinski {ι : Type} [Countable ι] (F : ι → Set ℝ) (hc : ∀ i, IsClosed (F i))
    (hd : Pairwise (Function.onFun Disjoint F)) (hU : (⋃ i, F i) = univ)
    (hne : ∀ i, (F i).Nonempty) (i₁ i₂ : ι) (h12 : i₁ ≠ i₂) : False := by
  let B : Set ℝ := {z | ∀ j, z ∉ interior (F j)}
  have hBc : IsClosed B := by
    have : B = (⋃ j, interior (F j))ᶜ := by ext z; simp [B]
    rw [this]
    exact (isOpen_iUnion fun j => isOpen_interior).isClosed_compl
  have hBne : B.Nonempty := by
    by_contra hB
    rw [not_nonempty_iff_eq_empty] at hB
    have hcov : (univ : Set ℝ) ⊆ ⋃ j, interior (F j) := by
      intro z _
      by_contra hz
      have : z ∈ B := fun j hj => hz (mem_iUnion.mpr ⟨j, hj⟩)
      rw [hB] at this
      exact this
    obtain ⟨k, hk⟩ := one_piece F hd univ isPreconnected_univ univ_nonempty hcov
    have : ∀ j, j ≠ k → False := fun j hj => by
      obtain ⟨w, hw⟩ := hne j
      exact disjoint_left.mp (hd hj) hw (hk (mem_univ w))
    by_cases h : i₁ = k
    · exact this i₂ (fun h' => h12 (h.trans h'.symm))
    · exact this i₁ h
  have : CompleteSpace B := hBc.completeSpace_coe
  have : Nonempty B := hBne.to_subtype
  have hUB : (⋃ j, ((↑) : B → ℝ) ⁻¹' F j) = univ := by
    rw [← preimage_iUnion, hU, preimage_univ]
  obtain ⟨i, ⟨x, hxB⟩, hW⟩ := nonempty_interior_of_iUnion_of_closed
    (fun j => (hc j).preimage continuous_subtype_val) hUB
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp (isOpen_interior (s := ((↑) : B → ℝ) ⁻¹' F i))
  have hxO : x ∈ O := by
    have : (⟨x, hxB⟩ : B) ∈ ((↑) : B → ℝ) ⁻¹' O := hOW ▸ hW
    exact this
  have hOB : ∀ z ∈ O, z ∈ B → z ∈ F i := by
    intro z hz hzB
    have : (⟨z, hzB⟩ : B) ∈ interior (((↑) : B → ℝ) ⁻¹' F i) := by
      rw [← hOW]; exact hz
    exact (interior_subset this : (⟨z, hzB⟩ : B) ∈ ((↑) : B → ℝ) ⁻¹' F i)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hxO
  have hnot : ¬ Metric.ball x ε ⊆ F i := fun h =>
    hxB i (mem_interior.mpr ⟨Metric.ball x ε, h, Metric.isOpen_ball, Metric.mem_ball_self hε⟩)
  obtain ⟨y, hy, hyF⟩ := not_subset.mp hnot
  have hxF : x ∈ F i := hOB x hxO hxB
  have hcovI : ∀ z, z ∈ Metric.ball x ε → z ∉ F i → z ∈ ⋃ j, interior (F j) := by
    intro z hz hzF
    by_contra hzU
    exact hzF (hOB z (hball hz) fun j hj => hzU (mem_iUnion.mpr ⟨j, hj⟩))
  rw [Metric.mem_ball, Real.dist_eq] at hy
  rcases lt_or_gt_of_ne (show x ≠ y from fun h => hyF (h ▸ hxF)) with hxy | hxy
  · -- `y > x`: last point `s` of `F i` in `[x, y]`
    have hK : IsCompact (F i ∩ Icc x y) := isCompact_Icc.inter_left (hc i)
    have hKne : (F i ∩ Icc x y).Nonempty := ⟨x, hxF, le_rfl, hxy.le⟩
    have hs := hK.sSup_mem hKne
    set s := sSup (F i ∩ Icc x y)
    have hsy : s < y := lt_of_le_of_ne hs.2.2 fun h => hyF (h ▸ hs.1)
    refine no_gap F hc hd i s y hsy (Or.inl hs.1) ?_ ?_
    · intro z hz hzF
      have : z ≤ s := le_csSup hK.bddAbove ⟨hzF, hs.2.1.trans hz.1.le, hz.2.le⟩
      linarith [hz.1]
    · intro z hz
      have hzF : z ∉ F i := fun hzF => by
        have : z ≤ s := le_csSup hK.bddAbove ⟨hzF, hs.2.1.trans hz.1.le, hz.2.le⟩
        linarith [hz.1]
      refine hcovI z ?_ hzF
      rw [Metric.mem_ball, Real.dist_eq]
      have := hs.2.1
      rw [abs_lt] at hy ⊢
      constructor <;> linarith [hz.1, hz.2]
  · -- `y < x`: first point `s` of `F i` in `[y, x]`
    have hK : IsCompact (F i ∩ Icc y x) := isCompact_Icc.inter_left (hc i)
    have hKne : (F i ∩ Icc y x).Nonempty := ⟨x, hxF, hxy.le, le_rfl⟩
    have hs := hK.sInf_mem hKne
    set s := sInf (F i ∩ Icc y x)
    have hys : y < s := lt_of_le_of_ne hs.2.1 fun h => hyF (h ▸ hs.1)
    refine no_gap F hc hd i y s hys (Or.inr hs.1) ?_ ?_
    · intro z hz hzF
      have : s ≤ z := csInf_le hK.bddBelow ⟨hzF, hz.1.le, hz.2.le.trans hs.2.2⟩
      linarith [hz.2]
    · intro z hz
      have hzF : z ∉ F i := fun hzF => by
        have : s ≤ z := csInf_le hK.bddBelow ⟨hzF, hz.1.le, hz.2.le.trans hs.2.2⟩
        linarith [hz.2]
      refine hcovI z ?_ hzF
      rw [Metric.mem_ball, Real.dist_eq]
      have := hs.2.2
      rw [abs_lt] at hy ⊢
      constructor <;> linarith [hz.1, hz.2]

end W4_mo_333512

theorem OMA.solution : type_of% @OMA.S_mo_333512_c2.main := by
  intro ι F hc hne hd hU ⟨i₁, i₂, h12⟩
  have hunc : ¬ Countable ι := fun h => W4_mo_333512.sierpinski F hc hd hU hne i₁ i₂ h12
  refine ⟨hunc, fun hN => hunc ?_⟩
  have hP : Set.Countable {i | 0 < MeasureTheory.volume (F i)} :=
    MeasureTheory.Measure.countable_meas_pos_of_disjoint_iUnion (fun i => (hc i).measurableSet) hd
  have : (Set.univ : Set ι).Countable := (hP.union hN).mono fun i _ => by
    rcases eq_zero_or_pos (MeasureTheory.volume (F i)) with h | h
    · exact Or.inr h
    · exact Or.inl h
  exact Set.countable_univ_iff.mp this
