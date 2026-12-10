import OMAStatements.S_mo_424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424.main := by
  intro G _ _ _ _ _ _ X _ _ _ _ _
  have hX : Finite X := by
    rcases isEmpty_or_nonempty X with h | ⟨⟨a⟩⟩
    · infer_instance
    · have hc : IsCompact (Set.range fun g : G => g • a) :=
        isCompact_range (continuous_id.smul continuous_const)
      have hr : (Set.range fun g : G => g • a) = Set.univ :=
        Set.eq_univ_of_forall fun x => MulAction.exists_smul_eq G a x
      rw [hr] at hc
      exact Set.finite_univ_iff.mp hc.finite_of_discrete
  exact ⟨hX, fun g a => Set.toFinite _⟩

