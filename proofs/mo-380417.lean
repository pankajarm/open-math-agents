import OMAStatements.S_mo_380417
import Mathlib
-- Credit: @pankajarm

namespace OMA.X380417

theorem sol : ∀ (G : Type) [Group G] (H : Subgroup G),
      (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) →
      let C := Subgroup.centralizer (H : Set G)
      let N := Subgroup.normalizer (H : Set G)
      H ≤ C ∧
      C ≤ N ∧
      (H.subgroupOf C).Normal ∧
      (H.subgroupOf N).Normal ∧
      ∃ (_ : (H.subgroupOf C).Normal) (_ : (H.subgroupOf N).Normal)
        (φ : (C ⧸ H.subgroupOf C) →* (N ⧸ H.subgroupOf N)),
        Function.Injective φ := by
  intro G _ H hH C N
  have hHC : H ≤ C := by
    intro h hh
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    exact hH g hg h hh
  have hCN : C ≤ N := Subgroup.centralizer_le_normalizer _
  have hNC : (H.subgroupOf C).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hHC).2 hCN
  have hNN : (H.subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (hHC.trans hCN)).2 le_rfl
  refine ⟨hHC, hCN, hNC, hNN, hNC, hNN,
    QuotientGroup.map _ _ (Subgroup.inclusion hCN) (fun x hx => by
      simpa [Subgroup.mem_subgroupOf] using hx), ?_⟩
  intro a b hab
  induction a using QuotientGroup.induction_on with | H a => ?_
  induction b using QuotientGroup.induction_on with | H b => ?_
  rw [QuotientGroup.map_mk, QuotientGroup.map_mk, QuotientGroup.eq] at hab
  rw [QuotientGroup.eq]
  simpa [Subgroup.mem_subgroupOf] using hab

end OMA.X380417

theorem OMA.solution : type_of% @OMA.S_mo_380417.main := OMA.X380417.sol
