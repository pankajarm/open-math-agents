import OMAStatements.S_mo_222116_c2
import Mathlib

namespace MO222116C2

open Set

theorem key (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (K L : Set X) (hK : IsCompact K) (hL : IsCompact L) :
    ∃ a b : C(X, ℝ), HasCompactSupport a ∧ HasCompactSupport b ∧
      (∀ x, a x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, b x ∈ Set.Icc (0 : ℝ) 1) ∧
      Set.EqOn a 1 K ∧ Set.EqOn b 1 L ∧
      ((K ∩ L).Nonempty → (⨆ x, |a x * b x|) = 1) ∧
      (K ∩ L = ∅ → (⨆ x, |a x * b x|) = 0) := by
  by_cases hKL : (K ∩ L).Nonempty
  · obtain ⟨a, ha1, -, hac, ha01⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
    obtain ⟨b, hb1, -, hbc, hb01⟩ :=
      exists_continuous_one_zero_of_isCompact hL isClosed_empty (disjoint_empty L)
    refine ⟨a, b, hac, hbc, ha01, hb01, ha1, hb1, ?_⟩
    refine ⟨fun _ => ?_, fun h => absurd (Set.nonempty_iff_ne_empty.mp hKL) (not_not.mpr h)⟩
    obtain ⟨x0, hx0K, hx0L⟩ := hKL
    have hbdd : ∀ x, |a x * b x| ≤ 1 := by
      intro x
      rw [abs_of_nonneg (mul_nonneg (ha01 x).1 (hb01 x).1)]
      exact mul_le_one₀ (ha01 x).2 (hb01 x).1 (hb01 x).2
    have : Nonempty X := ⟨x0⟩
    apply le_antisymm
    · exact ciSup_le hbdd
    · have h1 : |a x0 * b x0| = 1 := by
        rw [ha1 hx0K, hb1 hx0L]; simp
      rw [← h1]
      exact le_ciSup (f := fun x => |a x * b x|) ⟨1, by rintro _ ⟨y, rfl⟩; exact hbdd y⟩ x0
  · have hdis : Disjoint K L := by
      rw [Set.disjoint_iff_inter_eq_empty]; exact Set.not_nonempty_iff_eq_empty.mp hKL
    obtain ⟨U, V, hU, hV, hKU, hLV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hK hL hdis
    obtain ⟨a, ha1, ha0, hac, ha01⟩ :=
      exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
        (disjoint_compl_right_iff_subset.mpr hKU)
    obtain ⟨b, hb1, hb0, hbc, hb01⟩ :=
      exists_continuous_one_zero_of_isCompact hL hV.isClosed_compl
        (disjoint_compl_right_iff_subset.mpr hLV)
    refine ⟨a, b, hac, hbc, ha01, hb01, ha1, hb1, ?_⟩
    refine ⟨fun h => absurd h hKL, fun _ => ?_⟩
    have hz : (fun x => |a x * b x|) = fun _ => (0 : ℝ) := by
      funext x
      by_cases hxU : x ∈ U
      · have hxV : x ∉ V := fun hxV => (Set.disjoint_left.mp hUV) hxU hxV
        have : b x = 0 := hb0 hxV
        simp [this]
      · have : a x = 0 := ha0 hxU
        simp [this]
    rw [hz]
    exact Real.iSup_const_zero

end MO222116C2

theorem OMA.solution : type_of% @OMA.S_mo_222116_c2.main := by
  intro X _ _ _ K L hK hL
  exact MO222116C2.key X K L hK hL
