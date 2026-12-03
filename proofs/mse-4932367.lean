import OMAStatements.S_mse_4932367
import Mathlib

namespace OMA.W253BB
open OMA.S_mse_4932367

theorem step_lift {n : ℕ} (M : Rule n) (c : Configuration n) :
    step (extend M) (lift c) = lift (step M c) := by
  rcases c with ⟨tape, head, _ | q⟩
  · rfl
  · have hq : (Fin.castSucc q).val < n := q.isLt
    simp only [step, lift, Option.map_some]
    simp only [extend, dif_pos hq]
    have : (⟨(Fin.castSucc q).val, hq⟩ : Fin n) = q := rfl
    rw [this]

theorem run_lift {n : ℕ} (M : Rule n) (c : Configuration n) (t : ℕ) :
    run (extend M) (lift c) t = lift (run M c t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, ih, step_lift]

theorem aux : ∀ (n : ℕ) (M : Rule n) (c : Configuration n) (t : ℕ),
    run (extend M) (lift c) t = lift (run M c t) ∧
    ((run (extend M) (lift c) t).state = none ↔ (run M c t).state = none) := by
  intro n M c t
  refine ⟨run_lift M c t, ?_⟩
  rw [run_lift]
  simp [lift]

end OMA.W253BB

theorem OMA.solution : type_of% @OMA.S_mse_4932367.main := OMA.W253BB.aux
