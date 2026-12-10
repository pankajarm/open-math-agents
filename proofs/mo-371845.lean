import OMAStatements.S_mo_371845
import Mathlib

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371845.main) := by
  intro H
  have memlp : ∀ {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] {E : Type} [NormedAddCommGroup E] (a : α) (f : α → E),
      MemLp f 2 (Measure.dirac a) := by
    intro α _ _ E _ a f
    exact (memLp_const (f a)).ae_eq (ae_eq_dirac f).symm
  let w : OMA.S_mo_371845.Weights 1 := EuclideanSpace.single 0 1
  have hw : w ≠ 0 := by
    intro h
    have := congrArg (fun v => v 0) h
    simp [w] at this
  let ρ1 : OMA.S_mo_371845.P2 1 := ⟨Measure.dirac 0, inferInstance, memlp _ id⟩
  let ρ2 : OMA.S_mo_371845.P2 1 := ⟨Measure.dirac w, inferInstance, memlp _ id⟩
  have hinj := H 1 one_pos (Measure.dirac (0, 0)) inferInstance (fun ρ => memlp _ _)
  have hne : ρ1 ≠ ρ2 := by
    intro h
    have h2 := congrArg (fun ρ : OMA.S_mo_371845.P2 1 => ρ.val {w}) h
    simp [ρ1, ρ2, hw.symm] at h2
  apply hne
  apply hinj
  simp only
  rw [MemLp.toLp_eq_toLp_iff]
  refine (ae_eq_dirac _).trans ((Filter.EventuallyEq.trans ?_ (ae_eq_dirac _).symm))
  refine Filter.Eventually.of_forall (fun _ => ?_)
  simp [OMA.S_mo_371845.response, ρ1, ρ2]
