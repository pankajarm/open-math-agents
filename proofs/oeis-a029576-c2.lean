import OMAStatements.S_oeis_a029576_c2
import Mathlib.Data.Nat.Factorial.Basic

open OMA.S_oeis_a029576_c2

private theorem lookup (L : List Nat) (j : Nat) : L.getD j 0 ≤ L.sum := by
  induction L generalizing j with
  | nil => simp [List.getD]
  | cons x L ih =>
    cases j with
    | zero => rw [List.getD_cons_zero, List.sum_cons]; omega
    | succ j =>
      rw [List.getD_cons_succ, List.sum_cons]
      have := ih j
      omega

private theorem mapped (L : List Nat) (i c : Nat) :
    (L.map (fun t => c*t)).getD i 0 = c * L.getD i 0 := by
  induction L generalizing i with
  | nil => simp [List.getD]
  | cons x L ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem sumScale (L : List Nat) (c : Nat) :
    (L.map (fun t => c*t)).sum = c * L.sum := by
  induction L with
  | nil => simp
  | cons x L ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, Nat.mul_add]

private theorem shift (n j : Nat) :
    (row (n+1)).getD (j+1) 0 = (n+1)*(row n).getD j 0 := by
  rw [row, List.getD_cons_succ, mapped]

private theorem step (n : Nat) (he : (row n).getD 7 0 = (row n).getD 8 0) :
    clean (row (n+1)) = (n+2)*clean (row n) := by
  have h := shift n 7
  rw [he] at h
  change (row (n+1)).getD 8 0 = _ at h
  have hl := Nat.mul_le_mul_left (n+1) (lookup (row n) 8)
  unfold clean
  rw [h, row, List.sum_cons, sumScale, Nat.add_sub_assoc hl,
    ← Nat.mul_sub, Nat.succ_mul (n+1), Nat.add_comm]
  rfl

private theorem neighbors (n i : Nat) (hi : i < 8) (hn : n % 9 ≠ i) :
    (row n).getD i 0 = (row n).getD (i+1) 0 := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero =>
      cases i with
      | zero => omega
      | succ i => simp [row, List.getD]
    | succ n =>
      cases i with
      | succ i =>
        rw [shift, shift, ih n (by omega) i (by omega) (by omega)]
      | zero =>
        cases n with
        | zero => rfl
        | succ m =>
          have he := ih m (by omega) 7 (by decide) (by omega)
          change clean (row (m+1)) = (m+2)*(row (m+1)).getD 0 0
          exact step m he

theorem OMA.solution : type_of% @OMA.S_oeis_a029576_c2.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro n hn hmod
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  have he := neighbors m 7 (by decide) (by omega)
  change Nat.factorial (m+2) - clean (row (m+1)) =
    (m+2)*(Nat.factorial (m+1) - clean (row m))
  rw [Nat.factorial_succ, step m he, Nat.mul_sub]
