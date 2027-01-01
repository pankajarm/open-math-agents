import OMAStatements.S_oeis_a181381_c2
import Mathlib.Init

open OMA.S_oeis_a181381_c2


private theorem spec (m k n : Nat) (hn : n < m^3) :
    test m k n = true ↔ rep k n := by
  induction k generalizing n with
  | zero => simp [test,rep]
  | succ k ih =>
    simp only [test, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, rep]
    constructor
    · rintro ⟨a,_,ha,h⟩
      exact ⟨a,n-a^3,by omega,(ih _ (by omega)).mp h⟩
    · rintro ⟨a,b,e,h⟩
      have lt : a < m := by
        by_cases ge : m ≤ a
        · have := Nat.pow_le_pow_left ge 3
          omega
        · omega
      exact ⟨a,lt,by omega,(ih _ (by omega)).mpr (by rwa [show n-a^3=b by omega])⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a181381_c2.main := by
  refine ⟨spec, ?_, ?_, ?_⟩
  · intro m n hn
    rw [needsFive, Bool.and_eq_true, spec m 5 n hn, ← spec m 4 n hn]
    cases test m 4 n <;> simp
  · decide +kernel
  · decide +kernel
