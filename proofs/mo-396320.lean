import OMAStatements.S_mo_396320
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_396320.main := by
  intro F _ _
  refine ⟨inferInstance, fun n => ?_⟩
  have h := IsCyclic.card_powMonoidHom_ker (Fˣ) n
  have e : Nat.card {x : Fˣ // x ^ n = 1} = Nat.card (powMonoidHom n : Fˣ →* Fˣ).ker := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun x => by simp [MonoidHom.mem_ker])
  rw [e, h, Nat.card_units, Nat.card_eq_fintype_card, Nat.gcd_comm]
