import OMAStatements.S_oeis_a077220_c2
import Mathlib.Data.Nat.Find

open OMA.S_oeis_a077220_c2

private lemma maximumBound (l : List Nat) :
    ∃ b, ∀ x : Nat, x ∈ l → x ≤ b := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons y l ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+y, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := hb x h
      omega

private lemma existsNext (l : List Nat) : ∃ m, admissible l m := by
  obtain ⟨b,hb⟩ := maximumBound l
  let t := l.headD 0 + b + 1
  have big : t ≤ t * (2*t+1) := Nat.le_mul_of_pos_right _ (by omega)
  have ht : l.headD 0 + b < t * (2*t+1) := by unfold t at *; omega
  refine ⟨t * (2*t+1) - l.headD 0, ?_, by omega, 2*t, ?_⟩
  · intro h
    have := hb _ h
    omega
  · rw [Nat.add_sub_of_le (by omega : l.headD 0 ≤ t * (2*t+1)), Nat.mul_assoc]

private lemma spec (n : Nat) : admissible (history n) (a (n+1)) ∧
    ∀ m, admissible (history n) m → a (n+1) ≤ m := by
  classical
  have h := existsNext (history n)
  change admissible (history n) (chooseNext (history n)) ∧
    ∀ m, admissible (history n) m → chooseNext (history n) ≤ m
  unfold chooseNext
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun _ hm => Nat.find_min' h hm⟩

private lemma earlier {i n : Nat} (h : i ≤ n) : a i ∈ history n := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [a, history]
  | succ n ih =>
    rw [history]
    by_cases e : i = n+1
    · subst i
      exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr (ih (by omega)))

private lemma noRepeat {i j : Nat} (h : i < j) : a i ≠ a j := by
  cases j with
  | zero => omega
  | succ n =>
    intro e
    have hmem := earlier (i := i) (n := n) (by omega)
    rw [e] at hmem
    exact (spec n).1.1 hmem

theorem OMA.solution : type_of% @OMA.S_oeis_a077220_c2.main := by
  refine ⟨?_, spec⟩
  intro i j e
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact (noRepeat h e).elim
  · exact h
  · exact (noRepeat h e.symm).elim
