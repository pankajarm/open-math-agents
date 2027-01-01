import OMAStatements.S_mo_412023_c2
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Defs

open OMA.S_mo_412023_c2

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

private theorem included (S : Finset G) : S ⊆ grow S := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl hx⟩

private theorem stable (S : Finset G) :
    grow (run S (Fintype.card G)) = run S (Fintype.card G) := by
  have dichotomy (n : Nat) : grow (run S n) = run S n ∨ n ≤ (run S n).card := by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      rw [run]
      by_cases h : grow (run S n) = run S n
      · exact .inl (congrArg grow h)
      · have hn := ih.resolve_left h
        have hc := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨included (run S n),Ne.symm h⟩)
        exact .inr (by omega)
  rcases dichotomy (Fintype.card G) with he|he
  · exact he
  · exact (Finset.eq_of_subset_of_card_le (included _) (le_trans (Finset.card_le_univ _) he)).symm

private theorem start (S : Finset G) (n : Nat) : S ⊆ run S n := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact fun _ h => included (run S n) (ih h)

private theorem spec (k : Nat) (x : G) : x ∈ compute k ↔ derived k x := by
  induction k generalizing x with
  | zero => simp [compute,derived]
  | succ k ih =>
    rw [compute,derived]
    let S : Finset G := seeds (compute k)
    constructor
    · intro hx H h1 hmul hcomm
      have invariant (n : Nat) (z : G) (hz : z ∈ run S n) : H z := by
        induction n generalizing z with
        | zero =>
          change z ∈ seeds (compute k) at hz
          rcases (Finset.mem_filter.mp hz).2 with he|⟨a,b,ha,hb,rfl⟩
          · exact he.symm ▸ h1
          · exact hcomm a b ((ih a).mp ha) ((ih b).mp hb)
        | succ n step =>
          change z ∈ grow (run S n) at hz
          rcases (Finset.mem_filter.mp hz).2 with he|⟨a,b,ha,hb,rfl⟩
          · exact step z he
          · exact hmul a b (step a ha) (step b hb)
      exact invariant _ x hx
    · intro h
      apply h (fun y => y ∈ run S (Fintype.card G))
      · apply start S
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl rfl⟩
      · intro a b ha hb
        rw [← stable S]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr ⟨a,b,ha,hb,rfl⟩⟩
      · intro a b ha hb
        apply start S
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          .inr ⟨a,b,(ih a).mpr ha,(ih b).mpr hb,rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_412023_c2.main := by
  intro G grp fin dec k x
  rw [test,decide_eq_true_eq,spec]
