import OMAStatements.S_arxiv_2509_25938

open OMA.S_arxiv_2509_25938

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25938.main := by
  intro n R _ _ Q₂ _ u C X P hP hPC hprod
  classical
  by_contra hnot
  push_neg at hnot
  let Sbad : Finset (Exponent n) := X.support.filter (fun a => a ∉ C)
  have hSbad_ne : Sbad.Nonempty := by
    obtain ⟨a, haX, haC⟩ := hnot
    exact ⟨a, Finset.mem_filter.mpr ⟨haX, haC⟩⟩
  have hP_ne : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hP
  let a₀ : Exponent n := Sbad.max' hSbad_ne
  let b₀ : Exponent n := P.support.max' hP_ne
  have ha₀_mem : a₀ ∈ Sbad := Finset.max'_mem Sbad hSbad_ne
  have ha₀_X : a₀ ∈ X.support := (Finset.mem_filter.mp ha₀_mem).1
  have ha₀_notC : a₀ ∉ C := (Finset.mem_filter.mp ha₀_mem).2
  have hb₀_P : b₀ ∈ P.support := Finset.max'_mem P.support hP_ne
  have hb₀_C : b₀ ∈ C := hPC b₀ hb₀_P
  have hsum_notC : a₀ + b₀ ∉ C := by
    intro h
    apply ha₀_notC
    have heq : a₀ = (a₀ + b₀) - b₀ := by abel
    rw [heq]
    exact C.sub_mem h hb₀_C
  have hcoeff0 : productCoeff Q₂ u X P (a₀ + b₀) = 0 := by
    by_contra hne
    exact hsum_notC (hprod (a₀ + b₀) hne)
  unfold productCoeff at hcoeff0
  have hsingle :
      ∑ a ∈ X.support, X a * P (a₀ + b₀ - a) *
          (↑(u ^ (∑ i, ∑ j, ofLex a i * Q₂ i j * ofLex (a₀ + b₀ - a) j)) : R) =
      X a₀ * P b₀ *
        (↑(u ^ (∑ i, ∑ j, ofLex a₀ i * Q₂ i j * ofLex b₀ j)) : R) := by
    rw [Finset.sum_eq_single a₀]
    · simp only [add_sub_cancel_left]
    · intro a haX hane
      by_cases hP0 : P (a₀ + b₀ - a) = 0
      · simp [hP0]
      · exfalso
        have hb_supp : a₀ + b₀ - a ∈ P.support := Finsupp.mem_support_iff.mpr hP0
        have hb_C : a₀ + b₀ - a ∈ C := hPC _ hb_supp
        have ha_notC : a ∉ C := by
          intro haC
          apply hsum_notC
          have heq : a₀ + b₀ = a + (a₀ + b₀ - a) := by abel
          rw [heq]
          exact C.add_mem haC hb_C
        have ha_le : a ≤ a₀ := Finset.le_max' Sbad a (Finset.mem_filter.mpr ⟨haX, ha_notC⟩)
        have hb_le : a₀ + b₀ - a ≤ b₀ := Finset.le_max' P.support _ hb_supp
        have ha_lt : a < a₀ := lt_of_le_of_ne ha_le hane
        have hlt_sum : a + (a₀ + b₀ - a) < a₀ + b₀ := add_lt_add_of_lt_of_le ha_lt hb_le
        rw [add_sub_cancel] at hlt_sum
        exact lt_irrefl _ hlt_sum
    · intro h; exact absurd ha₀_X h
  rw [hsingle] at hcoeff0
  have hXa₀ : X a₀ ≠ 0 := Finsupp.mem_support_iff.mp ha₀_X
  have hPb₀ : P b₀ ≠ 0 := Finsupp.mem_support_iff.mp hb₀_P
  have hu_ne : (↑(u ^ (∑ i, ∑ j, ofLex a₀ i * Q₂ i j * ofLex b₀ j)) : R) ≠ 0 :=
    Units.ne_zero _
  exact mul_ne_zero (mul_ne_zero hXa₀ hPb₀) hu_ne hcoeff0
