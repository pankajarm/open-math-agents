import OMAStatements.S_oeis_a259776_c2
import Mathlib

/-
Route. A permutation with |p(i) - i| = 1 everywhere is forced, by strong induction on i, to send
an even i to i + 1 and an odd i to i - 1; for odd n the last index has no image, for even n this
involution is the only one. The recurrence facts then follow from the parity formula.
-/

namespace OMA.P_oeis_a259776_c2
open OMA.S_oeis_a259776_c2

theorem step_of {n : ℕ} {p : Equiv.Perm (Fin n)}
    (hp : ∀ i : Fin n, 1 ≤ Int.natAbs ((p i : ℤ) - (i : ℤ)) ∧ Int.natAbs ((p i : ℤ) - (i : ℤ)) ≤ 1)
    (i : Fin n) : ((p i : ℕ) = (i : ℕ) + 1) ∨ ((p i : ℕ) + 1 = (i : ℕ)) := by
  have h := hp i
  have h1 : Int.natAbs ((p i : ℤ) - (i : ℤ)) = 1 := by omega
  rcases Int.natAbs_eq_iff.mp h1 with h2 | h2 <;> push_cast at h2 <;> omega

theorem forced {n : ℕ} {p : Equiv.Perm (Fin n)}
    (hp : ∀ i : Fin n, 1 ≤ Int.natAbs ((p i : ℤ) - (i : ℤ)) ∧ Int.natAbs ((p i : ℤ) - (i : ℤ)) ≤ 1) :
    ∀ m : ℕ, ∀ i : Fin n, (i : ℕ) = m →
      (if (i : ℕ) % 2 = 0 then (p i : ℕ) = (i : ℕ) + 1 else (p i : ℕ) + 1 = (i : ℕ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    have hs := step_of hp i
    split_ifs with he
    · rcases hs with hs | hs
      · exact hs
      · exfalso
        have hi2 : 2 ≤ (i : ℕ) := by omega
        let j : Fin n := ⟨(i : ℕ) - 2, by omega⟩
        have hj := ih ((i : ℕ) - 2) (by omega) j rfl
        have hje : (j : ℕ) % 2 = 0 := by simp only [j]; omega
        rw [if_pos hje] at hj
        have : p j = p i := Fin.ext (by simp only [j] at hj ⊢; omega)
        have := congrArg Fin.val (p.injective this)
        simp only [j] at this
        omega
    · rcases hs with hs | hs
      · exfalso
        let t : Fin n := ⟨(i : ℕ) - 1, by omega⟩
        let q := p.symm t
        have hq : p q = t := by simp [q]
        have hq2 := step_of hp q
        rw [hq] at hq2
        simp only [t] at hq2
        rcases Nat.lt_or_ge (q : ℕ) (i : ℕ) with hlt | hge
        · have hh := ih (q : ℕ) (by omega) q rfl
          have hqo : ¬ (q : ℕ) % 2 = 0 := by omega
          rw [if_neg hqo, hq] at hh
          simp only [t] at hh
          omega
        · have : q = i := Fin.ext (by omega)
          rw [this] at hq
          have := congrArg Fin.val hq
          simp only [t] at this
          omega
      · exact hs


def sigF (n : ℕ) (hn : n % 2 = 0) (i : Fin n) : Fin n :=
  if h : (i : ℕ) % 2 = 0 then ⟨(i : ℕ) + 1, by omega⟩ else ⟨(i : ℕ) - 1, by omega⟩

theorem sigF_val (n : ℕ) (hn : n % 2 = 0) (i : Fin n) :
    ((sigF n hn i : Fin n) : ℕ) = if (i : ℕ) % 2 = 0 then (i : ℕ) + 1 else (i : ℕ) - 1 := by
  unfold sigF; split_ifs <;> rfl

theorem sigF_invol (n : ℕ) (hn : n % 2 = 0) : Function.Involutive (sigF n hn) := by
  intro i
  apply Fin.ext
  rw [sigF_val, sigF_val]
  split_ifs <;> omega

theorem count_one (n : ℕ) : dispPermCount n 1 = if n % 2 = 0 then 1 else 0 := by
  unfold dispPermCount
  split_ifs with hn
  · rw [Finset.card_eq_one]
    refine ⟨(sigF_invol n hn).toPerm, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hp
      ext i
      have h := forced hp (i : ℕ) i rfl
      simp only [Function.Involutive.coe_toPerm]
      rw [sigF_val]
      split_ifs at h ⊢ <;> omega
    · rintro rfl i
      simp only [Function.Involutive.coe_toPerm]
      rw [sigF_val]
      split_ifs with h <;> push_cast [h] <;> omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have h := forced hp (n - 1) ⟨n - 1, by omega⟩ rfl
    have hlt := (p ⟨n - 1, by omega⟩).isLt
    simp only at h
    split_ifs at h <;> omega

theorem rec_facts (u : ℕ → ℚ) (hu : ∀ n, u n = if n % 2 = 0 then 1 else 0) :
    MinimalRecOrder u 2 := by
  refine ⟨⟨![1, 0], 0, fun n _ => ?_⟩, fun r hr => ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [hu, hu, hu]
    have : (n + 2) % 2 = n % 2 := by omega
    rw [this]; simp
  · rintro ⟨c, N, hc⟩
    interval_cases r
    · have h := hc (2 * N) (by omega)
      rw [hu] at h
      simp at h
    · have h := hc (2 * N + 1) (by omega)
      rw [hu] at h
      have h1 : (2 * N + 1 + 1) % 2 = 0 := by omega
      have h2 : ¬ (2 * N + 1 + (0 : Fin 1).1) % 2 = 0 := by simp
      rw [if_pos h1] at h
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
      rw [hu, if_neg h2] at h
      simp at h

end OMA.P_oeis_a259776_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a259776_c2.main := by
  refine ⟨OMA.P_oeis_a259776_c2.count_one, ?_⟩
  have h2 : OMA.S_oeis_a259776_c2.orderA005317 1 = 2 := by decide
  rw [h2]
  exact OMA.P_oeis_a259776_c2.rec_facts _
    (fun n => by rw [OMA.P_oeis_a259776_c2.count_one]; push_cast; split_ifs <;> simp)
