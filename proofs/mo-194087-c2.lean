import OMAStatements.S_mo_194087_c2
import Mathlib

namespace W194087
open OMA.S_mo_194087_c2

theorem exists_mem_of_iUnion {I J : Type} {δ : Cardinal.{0}} (U : Ultrafilter I)
    (hU : IsKappaComplete δ (U : Filter I)) (hJ : Cardinal.mk J < δ) (S : J → Set I)
    (h : (⋃ j, S j) ∈ U) : ∃ j, S j ∈ U := by
  by_contra hne
  push Not at hne
  have hc : ∀ j, (S j)ᶜ ∈ (U : Filter I) := fun j => Ultrafilter.compl_mem_iff_notMem.mpr (hne j)
  have hi := hU J hJ (fun j => (S j)ᶜ) hc
  have : (⋂ j, (S j)ᶜ) ∩ (⋃ j, S j) ∈ (U : Filter I) := Filter.inter_mem hi h
  have hemp : (⋂ j, (S j)ᶜ) ∩ (⋃ j, S j) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_iUnion,
      Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro h1 j h2
    exact h1 j h2
  rw [hemp] at this
  exact U.neBot.ne (Filter.empty_mem_iff_bot.mp this)

end W194087

theorem OMA.solution : type_of% @OMA.S_mo_194087_c2.main := by
  intro δ κ hκ hsc L T hT hδ
  obtain ⟨hrestr, hne, _⟩ := hT
  have hκ0 : Cardinal.aleph0 ≤ κ := hκ.aleph0_le
  let I : Type := {Y : Set L // Cardinal.mk Y < κ}
  let cone : Set L → Set I := fun A => {Y | A ⊆ Y.1}
  let F : Filter I :=
    { sets := {S | ∃ A : Set L, Cardinal.mk A < κ ∧ cone A ⊆ S}
      univ_sets := ⟨∅, by simpa using lt_of_lt_of_le Cardinal.aleph0_pos hκ0, fun _ _ => trivial⟩
      sets_of_superset := by
        rintro S S' ⟨A, hA, hS⟩ hSS
        exact ⟨A, hA, hS.trans hSS⟩
      inter_sets := by
        rintro S S' ⟨A, hA, hS⟩ ⟨B, hB, hS'⟩
        refine ⟨A ∪ B, lt_of_le_of_lt (Cardinal.mk_union_le A B)
          (Cardinal.add_lt_of_lt hκ0 hA hB), ?_⟩
        intro Y hY
        exact ⟨hS (Set.subset_union_left.trans hY), hS' (Set.subset_union_right.trans hY)⟩ }
  have hconeF : ∀ A : Set L, Cardinal.mk A < κ → cone A ∈ F := fun A hA => ⟨A, hA, le_rfl⟩
  have hFne : F.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have : (∅ : Set I) ∈ F := by rw [hbot]; exact Filter.mem_bot
    obtain ⟨A, hA, hs⟩ := this
    exact hs (show (⟨A, hA⟩ : I) ∈ cone A from Set.Subset.rfl)
  have hFc : OMA.S_mo_194087_c2.IsKappaComplete κ F := by
    intro J hJ S hS
    choose A hA hAS using hS
    refine ⟨⋃ j, A j, ?_, ?_⟩
    · exact lt_of_le_of_lt Cardinal.mk_iUnion_le_sum_mk (Cardinal.sum_lt_of_isRegular hκ hJ hA)
    · intro Y hY
      simp only [Set.mem_iInter]
      intro j
      exact hAS j ((Set.subset_iUnion A j).trans hY)
  obtain ⟨U, hUF, hUc⟩ := hsc I F hFne hFc
  have hconeU : ∀ A : Set L, Cardinal.mk A < κ → cone A ∈ U := fun A hA => hUF (hconeF A hA)
  choose D hD using fun Y : I => hne Y.1 Y.2
  classical
  let good : L → Set I := fun x => {Y | ∃ h : x ∈ Y.1, D Y ⟨x, h⟩ = true}
  refine ⟨fun x => decide (good x ∈ U), ?_⟩
  intro X hX
  let S : T X → Set I := fun g => {Y | ∃ h : X ⊆ Y.1, (fun x : X => D Y ⟨x.1, h x.2⟩) = g.1}
  have hcov : (⋃ g, S g) ∈ U := by
    refine Filter.mem_of_superset (hconeU X hX) ?_
    intro Y hY
    simp only [Set.mem_iUnion]
    refine ⟨⟨fun x : X => D Y ⟨x.1, hY x.2⟩, ?_⟩, hY, rfl⟩
    exact hrestr Y.1 X hY Y.2 (D Y) (hD Y)
  obtain ⟨g, hg⟩ := W194087.exists_mem_of_iUnion U hUc (hδ X hX) S hcov
  have key : (fun x : X => decide (good x.1 ∈ U)) = g.1 := by
    funext x
    cases hgx : g.1 x
    · rw [decide_eq_false_iff_not]
      intro hgood
      have hi : S g ∩ good x.1 ∈ (U : Filter I) := Filter.inter_mem hg hgood
      have hemp : S g ∩ good x.1 = ∅ := by
        ext Y
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨h, hY⟩ ⟨h', hY'⟩
        have := congrFun hY x
        rw [hgx] at this
        rw [this] at hY'
        exact Bool.false_ne_true hY'
      rw [hemp] at hi
      exact U.neBot.ne (Filter.empty_mem_iff_bot.mp hi)
    · rw [decide_eq_true_iff]
      refine Filter.mem_of_superset hg ?_
      rintro Y ⟨h, hY⟩
      refine ⟨h x.2, ?_⟩
      have := congrFun hY x
      exact this.trans hgx
  show (fun x : X => decide (good x.1 ∈ U)) ∈ T X
  rw [key]
  exact g.2
