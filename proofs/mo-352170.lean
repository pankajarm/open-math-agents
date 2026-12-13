import OMAStatements.S_mo_352170
import Mathlib.Order.Monotone.Basic

theorem OMA.solution : type_of% @OMA.S_mo_352170.main := by
  intro T _ hPruned hNoChain
  have hE : ∀ t : T, False := by
    intro t
    apply hNoChain
    let f : ℕ → T := fun n => Nat.rec t (fun _ s => Classical.choose (hPruned s)) n
    refine ⟨f, strictMono_nat_of_lt_succ (fun n => ?_)⟩
    exact Classical.choose_spec (hPruned (f n))
  refine ⟨fun U _ hU => (hE hU.some).elim, fun U hU _ => hE (hU.1 0).2.some,
    fun U hU _ => hE (hU.1 0).2.some⟩
