import OMAStatements.S_oeis_a094339_c2
import Mathlib.Data.Nat.Find

open OMA.S_oeis_a094339_c2

private lemma chooseSpec (l : List Nat) (h : ∃ m, admissible l m) :
    admissible l (chooseNext l) ∧ ∀ m, admissible l m → chooseNext l ≤ m := by
  classical
  unfold chooseNext
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun _ hm => Nat.find_min' h hm⟩

private lemma stepBound (n : Nat) :
    0 < (history n).sum ∧ ∃ m, admissible (history n) m ∧ m ≤ (history n).sum := by
  induction n with
  | zero => exact ⟨by decide, 1, by simp [admissible, history]⟩
  | succ n ih =>
    obtain ⟨pos, m, hm, _⟩ := ih
    have chosen := (chooseSpec _ ⟨m,hm⟩).1.2.1
    rw [history, List.sum_cons]
    refine ⟨by omega, chooseNext (history n) + (history n).sum, ?_, Nat.le_refl _⟩
    unfold admissible
    rw [List.sum_cons]
    refine ⟨?_, by omega, Nat.dvd_refl _⟩
    intro he
    rcases List.mem_cons.mp he with e | mem
    · omega
    · have le : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum := by
        intro l x
        induction l with
        | nil => simp
        | cons y t ih =>
          rw [List.sum_cons, List.mem_cons]
          rintro (rfl|hx)
          · omega
          · have := ih hx
            omega
      have := le _ _ mem
      omega

private lemma spec (n : Nat) : admissible (history n) (a (n+1)) ∧
    a (n+1) ≤ (history n).sum ∧ ∀ m, admissible (history n) m → a (n+1) ≤ m := by
  obtain ⟨_, m, hm, le⟩ := stepBound n
  have cp := chooseSpec _ ⟨m,hm⟩
  exact ⟨cp.1, Nat.le_trans (cp.2 _ hm) le, cp.2⟩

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

theorem OMA.solution : type_of% @OMA.S_oeis_a094339_c2.main := by
  refine ⟨?_, spec⟩
  intro i j e
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact (noRepeat h e).elim
  · exact h
  · exact (noRepeat h e.symm).elim
