import OMAStatements.S_oeis_a101348_c2
import Mathlib.Init

open OMA.S_oeis_a101348_c2

private def changeBy (n : Nat) : Int := if base n = 0 then 0 else 4

private theorem shift (n : Nat) : formula (n+12) = formula n + changeBy n := by
  have h : base (n+12) = base n := by unfold base; rw [Nat.add_mod_right]
  unfold formula changeBy
  rw [h]
  split <;> omega

private theorem periodic (n : Nat) : err changeBy (n+12) = err changeBy n := by
  unfold err
  apply congrArg residual
  funext i
  unfold changeBy base
  rw [show n+12+i = n+i+12 by omega,Nat.add_mod_right]

private theorem advance (n : Nat) :
    err formula (n+12) = err formula n + err changeBy n := by
  have h : (fun i => formula (n+12+i)) =
      (fun i => formula (n+i) + changeBy (n+i)) := by
    funext i
    rw [show n+12+i = n+i+12 by omega,shift]
  unfold err
  rw [h]
  simp only [residual]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a101348_c2.main := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  have checked : ∀ i : Fin 12, err formula i.val = 0 ∧ err changeBy i.val = 0 := by
    decide +kernel
  have allN (n : Nat) : err formula n = 0 ∧ err changeBy n = 0 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < 12
      · exact checked ⟨n,h⟩
      · have prev := ih (n-12) (by omega)
        have ha := advance (n-12)
        have hp := periodic (n-12)
        rw [Nat.sub_add_cancel (by omega)] at ha hp
        omega
  exact fun n => (allN n).1
