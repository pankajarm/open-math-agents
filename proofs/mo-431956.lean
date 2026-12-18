import OMAStatements.S_mo_431956
import Mathlib.Tactic

open OMA.S_mo_431956 in
theorem OMA.solution : type_of% @OMA.S_mo_431956.main := by
  intro K _ u hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    constructor
    · intro hc
      refine ⟨fun i n => c (i+1) n, fun i n => c (i-1) n, ?_⟩
      funext i n
      simp only [first, X]
      split_ifs with h1 h2
      · congr 1; omega
      · congr 1; omega
      · have : i = 0 := by omega
        subst this; exact hc n
    · rintro ⟨a, b, rfl⟩ j
      simp [first, X]
  · intro a b
    constructor
    · intro h
      have ha : ∀ i n, 0 ≤ i → a i n = 0 := by
        intro i n hi
        have := congrFun (congrFun h (i+1)) n
        simp only [first, X, O] at this
        split_ifs at this with h1 h2
        · omega
        · simpa using this
        · omega
      have hb : ∀ i n, i ≤ 0 → b i n = 0 := by
        intro i n hi
        have := congrFun (congrFun h (i-1)) n
        simp only [first, X, O] at this
        split_ifs at this with h1 h2
        · simpa using this
        · omega
        · omega
      refine ⟨fun i n => a (i-1) n, fun i n => b (i+1) n, ?_, ?_⟩
      · funext i n
        simp only [Y]
        split_ifs with h1
        · congr 1; omega
        · exact ha i n (by omega)
      · funext i n
        simp only [X]
        split_ifs with h1
        · congr 1; omega
        · exact hb i n (by omega)
    · rintro ⟨p, q, rfl, rfl⟩
      funext i n
      simp only [first, X, Y, O]
      split_ifs <;> first | rfl | omega
  · intro a
    constructor
    · intro h
      have ha : ∀ i n, 0 ≤ i → a i n = 0 := by
        intro i n hi
        have := congrFun (congrFun h (i+1)) n
        simp only [X, O] at this
        split_ifs at this with h1
        · simpa using this
        · omega
      refine ⟨fun i n => a (i-1) n, ?_⟩
      funext i n
      simp only [Y]
      split_ifs with h1
      · congr 1; omega
      · exact ha i n (by omega)
    · rintro ⟨p, rfl⟩
      funext i n
      simp only [X, Y, O]
      split_ifs <;> first | rfl | omega
  · intro a
    constructor
    · intro h
      have hb : ∀ i n, i ≤ 0 → a i n = 0 := by
        intro i n hi
        have := congrFun (congrFun h (i-1)) n
        simp only [Y, O] at this
        split_ifs at this with h1
        · simpa using this
        · omega
      refine ⟨fun i n => a (i+1) n, ?_⟩
      funext i n
      simp only [X]
      split_ifs with h1
      · congr 1; omega
      · exact hb i n (by omega)
    · rintro ⟨p, rfl⟩
      funext i n
      simp only [X, Y, O]
      split_ifs <;> first | rfl | omega
  · refine ⟨fun _ => u, z, ?_, ?_⟩
    · funext n; cases n <;> rfl
    · rintro ⟨p, hp, -⟩
      exact hu (congrFun hp 0)
  · refine ⟨z, fun _ => u, ?_, ?_⟩
    · funext n; cases n <;> rfl
    · rintro ⟨q, -, hq⟩
      exact hu (congrFun hq 0)
  · intro a
    constructor
    · intro h
      refine ⟨fun n => a (n+1), ?_⟩
      funext n
      cases n with
      | zero => exact h
      | succ n => rfl
    · rintro ⟨b, rfl⟩
      rfl
