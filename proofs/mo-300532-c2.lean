import OMAStatements.S_mo_300532_c2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose

open OMA.S_mo_300532_c2

theorem OMA.solution : type_of% @OMA.S_mo_300532_c2.main := by
  classical
  intro p d r hp hd L
  let k : Nat → Nat := Nat.rec 0 (fun _ j => j + (d*j+1))
  let w := fun n => d*k n + 1
  have step (n : Nat) : k (n+1) = k n + w n := rfl
  have mono : Monotone k := monotone_nat_of_le_succ fun n => by rw [step]; omega
  let ind (n : Nat) (i : Fin (w n)) : Fin (k n + w n) :=
    ⟨k n + i.val, Nat.add_lt_add_left i.isLt _⟩
  have hole (n : Nat) : ∃ b : Fin (w n) → Fin (p ^ r), ∀ a,
      (fun i => L n (k n + w n) a (ind n i)) ≠ b := by
    by_contra! h
    let f := fun a i => L n (k n + w n) a (ind n i)
    have hcard := Fintype.card_le_of_surjective f h
    rw [Fintype.card_fin, Fintype.card_pi_const, Fintype.card_fin, ← pow_mul] at hcard
    have hl : d * (k n + w n) < r * w n := by
      have hh := Nat.mul_le_mul_right (w n) hd
      rw [Nat.succ_mul] at hh
      rw [Nat.mul_add]
      unfold w at *
      omega
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right hp hl)) hcard
  choose b hb using hole
  let addr := fun t : (Σ n, Fin (w n)) => k t.1 + t.2.val
  have hinj : Function.Injective addr := by
    rintro ⟨n,i⟩ ⟨m,j⟩ he
    change k n + i.val = k m + j.val at he
    have h : n = m := by
      rcases Nat.lt_trichotomy n m with h | h | h
      · have hh := mono h
        change k (n+1) ≤ k m at hh
        rw [step] at hh
        omega
      · exact h
      · have hh := mono h
        change k (m+1) ≤ k n at hh
        rw [step] at hh
        omega
    subst m
    have : i = j := Fin.ext (Nat.add_left_cancel he)
    rw [this]
  let digit := fun t : (Σ n, Fin (w n)) => b t.1 t.2
  let z := fun j => if h : ∃ t, addr t = j then digit h.choose
      else (⟨0, Nat.pow_pos (by omega : 0 < p)⟩ : Fin (p^r))
  have read (t : Σ n, Fin (w n)) : z (addr t) = digit t := by
    have ht : ∃ s, addr s = addr t := ⟨t, rfl⟩
    unfold z
    rw [dif_pos ht, hinj ht.choose_spec]
  refine ⟨z, fun n => ⟨k n + w n, ?_⟩⟩
  intro a he
  apply hb n a
  funext i
  exact (congrFun he (ind n i)).symm.trans (read ⟨n,i⟩)
