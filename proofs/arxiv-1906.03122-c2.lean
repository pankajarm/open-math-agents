import OMAStatements.S_arxiv_1906_03122_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Topology.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_1906_03122_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_03122_c2.main := by
  intro I P B _ _ _ w x hw ht hc
  classical
  have den : 0 < (2 - ∑ i, w i) / 2 := by linarith
  have total : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => (hw i).le
  have criterion : ∀ b, semistable w (x b) ↔
      ∀ i, 2 * block w (x b) (x b i) ≤ ∑ j, w j := by
    intro b
    constructor
    · intro h i
      have u := (le_div_iff₀ den).mp (h (x b i))
      linarith
    · intro h p
      apply (le_div_iff₀ den).mpr
      by_cases a : ∃ i, x b i = p
      · obtain ⟨i,rfl⟩ := a
        linarith [h i]
      · have u : block w (x b) p = 0 := by
          have e : Finset.univ.filter (fun i => x b i = p) = ∅ := by
            ext i
            simp [show x b i ≠ p from fun e => a ⟨i,e⟩]
          simp [block,e]
        linarith
  refine ⟨criterion, ?_⟩
  let V := fun (b : B) (i j : I) => {t : B | x t i = x t j → x b i = x b j}
  let U := fun b => ⋂ i, ⋂ j, V b i j
  have op : ∀ b, IsOpen (U b) := by
    intro b
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases e : x b i = x b j
    · have a : V b i j = Set.univ := by ext t; simp [V,e]
      rw [a]
      exact isOpen_univ
    · have a : V b i j = {t | x t i = x t j}ᶜ := by ext t; simp [V,e]
      rw [a]
      exact isOpen_compl_iff.mpr (hc i j)
  have cover : {t | semistable w (x t)} = ⋃ b ∈ {b | semistable w (x b)}, U b := by
    ext t
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨h,
        Set.mem_iInter.mpr fun _ => Set.mem_iInter.mpr fun _ => id⟩⟩
    · intro h
      obtain ⟨b,hb⟩ := Set.mem_iUnion.mp h
      obtain ⟨good,mem⟩ := Set.mem_iUnion.mp hb
      apply (criterion t).mpr
      intro i
      have le : block w (x t) (x t i) ≤ block w (x b) (x b i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          have same : x t j = x t i → x b j = x b i :=
            Set.mem_iInter.mp (Set.mem_iInter.mp mem j) i
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, same (Finset.mem_filter.mp hj).2⟩
        · exact fun j _ _ => (hw j).le
      linarith [(criterion b).mp good i]
  rw [cover]
  exact isOpen_biUnion fun b _ => op b
