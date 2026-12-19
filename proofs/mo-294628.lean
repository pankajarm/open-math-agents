import OMAStatements.S_mo_294628
import Mathlib
-- Credit: @pankajarm

namespace OMA.X266w1

open OMA.S_mo_294628

theorem liftOp {D : Tower} (n : Nat) (U : D.C n → Prop) (hU : D.Op n U) :
    ∀ m, n ≤ m → ∃ V : D.C m → Prop, D.Op m V ∧ ∀ s : Section D, V (s.val m) ↔ U (s.val n) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨U, hU, fun _ => Iff.rfl⟩
  | succ m _ ih =>
    obtain ⟨V, hV, hVs⟩ := ih
    refine ⟨fun p => V (D.res m p), D.cont m V hV, fun s => ?_⟩
    simp only [s.compat]
    exact hVs s

theorem combine {D : Tower} (L : List (Test D)) :
    ∃ N, ∃ U : D.C N → Prop, D.Op N U ∧ ∀ s : Section D, U (s.val N) ↔ passes s L := by
  induction L with
  | nil => exact ⟨0, fun _ => True, D.all 0, fun s => by simp [passes]⟩
  | cons t L ih =>
    obtain ⟨N, U, hU, hUs⟩ := ih
    obtain ⟨V1, h1, h1s⟩ := liftOp N U hU (max N t.n) (le_max_left _ _)
    obtain ⟨V2, h2, h2s⟩ := liftOp t.n t.U t.op (max N t.n) (le_max_right _ _)
    refine ⟨max N t.n, fun p => V1 p ∧ V2 p, D.inter _ _ _ h1 h2, fun s => ?_⟩
    simp only [passes, List.forall_mem_cons] at hUs ⊢
    rw [h1s, h2s, hUs]
    exact And.comm

end OMA.X266w1

theorem OMA.solution : type_of% @OMA.S_mo_294628.main := by
  intro D A B j f hdense W hW ⟨x, hx⟩
  obtain ⟨L, hxL, hL⟩ := hW x hx
  obtain ⟨N, U, hU, hUs⟩ := OMA.X266w1.combine L
  obtain ⟨a, ha⟩ := hdense N U hU ⟨(j x).val N, (hUs (j x)).2 hxL⟩
  exact ⟨a, hL _ ((hUs _).1 ha)⟩
