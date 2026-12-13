import OMAStatements.S_mo_417146
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_417146

theorem aux_compact_fun (n : ℕ) (L : NNReal) :
    IsCompact {g : unitCube n → ℝ | (∀ x, |g x| ≤ L) ∧ LipschitzWith L g} := by
  have hK : IsCompact (Set.pi Set.univ (fun _ : unitCube n => Set.Icc (-(L : ℝ)) L)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hK.of_isClosed_subset ?_ ?_
  · have hc : IsClosed {g : unitCube n → ℝ | ∀ x, |g x| ≤ L} := by
      have : {g : unitCube n → ℝ | ∀ x, |g x| ≤ L} = ⋂ x, {g : unitCube n → ℝ | |g x| ≤ L} := by
        ext g; simp
      rw [this]
      exact isClosed_iInter fun x => isClosed_le (continuous_apply x).abs continuous_const
    exact hc.inter (isClosed_setOfPred_lipschitzWith L)
  · intro g hg x _
    exact abs_le.mp (hg.1 x)

theorem aux_all :
    ∀ (n : ℕ) (L : NNReal),
      IsCompact {f : C(unitCube n, ℝ) | (∀ x : unitCube n, |f x| ≤ L) ∧ LipschitzWith L f} := by
  intro n L
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have : ContinuousMap.toFun '' {f : C(unitCube n, ℝ) | (∀ x : unitCube n, |f x| ≤ L) ∧
        LipschitzWith L f} = {g : unitCube n → ℝ | (∀ x, |g x| ≤ L) ∧ LipschitzWith L g} := by
      ext g
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact hf
      · intro hg
        exact ⟨⟨g, hg.2.continuous⟩, hg, rfl⟩
    rw [this]
    exact aux_compact_fun n L
  · exact (LipschitzWith.uniformEquicontinuous _ L (fun c => c.2.2)).equicontinuous

end OMA.S_mo_417146

theorem OMA.solution : type_of% @OMA.S_mo_417146.main := OMA.S_mo_417146.aux_all
