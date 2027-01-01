import OMAStatements.S_oeis_a168506_c2
import Mathlib.Tactic.Ring

open OMA.S_oeis_a168506_c2

private theorem multiple {α : Type} (L : List α) (f : α → Nat)
    (h : ∀ i, 4 ∣ f i) : 4 ∣ (L.map f).sum := by
  induction L with
  | nil => exact Nat.dvd_zero _
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons]
    exact Nat.dvd_add (h x) ih

private theorem splitCount (n : Nat) : ∃ k : Nat, D n = 2*C n + 4*k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ⟨0, by decide +kernel⟩
    | 1 => exact ⟨0, by decide +kernel⟩
    | m+2 =>
      have h (i : Fin (m+1)) : 4 ∣ D i.val * D (m-i.val) := by
        obtain ⟨a,ha⟩ := ih i.val (by omega)
        obtain ⟨b,hb⟩ := ih (m-i.val) (by omega)
        refine ⟨(C i.val + 2*a) * (C (m-i.val) + 2*b), ?_⟩
        rw [ha,hb]
        ring
      obtain ⟨k,hk⟩ := multiple (List.finRange (m+1))
        (fun i => D i.val * D (m-i.val)) h
      exact ⟨k,by rw [D,hk]⟩

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a168506_c2.main := by
  exact ⟨splitCount, by decide +kernel⟩
