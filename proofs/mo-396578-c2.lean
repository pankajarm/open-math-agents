import OMAStatements.S_mo_396578_c2
import Mathlib.Init

open OMA.S_mo_396578_c2

theorem OMA.solution : type_of% @OMA.S_mo_396578_c2.main := by
  intro p m hp hm
  have excess : ∀ n, 2*n + failures m n ≤ count p m n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      have h := hm n
      have hplus := hp n
      have hn : 1 ≤ (m n).length := List.length_pos_of_mem h
      have hs : (m n).length = 1 → m n = [0] := by
        cases x : m n with
        | nil => simp
        | cons a as =>
          cases as with
          | nil =>
            simp [x] at h
            simp [h]
          | cons b bs => simp
      unfold failures count at *
      rw [prefixTotal, prefixTotal]
      split
      · omega
      · have hne : (m n).length ≠ 1 := fun hlen => by exact (by assumption : m n ≠ [0]) (hs hlen)
        omega
  refine ⟨excess, ?_⟩
  intro avg
  have density : ∀ d : Nat, 0 < d → ∃ N, ∀ n, N ≤ n → d * failures m n ≤ n := by
    intro d hd
    obtain ⟨N, hN⟩ := avg d hd
    refine ⟨N, ?_⟩
    intro n hn
    have h := Nat.le_trans (Nat.mul_le_mul_left d (excess n)) (hN n hn)
    rw [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.one_mul] at h
    omega
  refine ⟨density, ?_⟩
  intro k
  apply Classical.byContradiction
  intro h
  have lower : ∀ n, n ≤ k + failures m n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      by_cases hk : k ≤ n
      · have hn : m n ≠ [0] := fun he => h ⟨n, hk, he⟩
        unfold failures at *
        rw [prefixTotal, if_neg hn]
        omega
      · omega
  obtain ⟨N, hN⟩ := density 2 (by decide)
  have h₁ := lower (N+2*k+1)
  have h₂ := hN (N+2*k+1) (by omega)
  omega
