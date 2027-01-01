import OMAStatements.S_oeis_a122834_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a122834_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a122834_c2.main := by
  have certificate : ∀ n d : Nat, 2 ≤ d → d < n → d ∣ n → ¬ n.Prime :=
    fun _ d h1 h2 hd hp => (Nat.prime_def_lt'.mp hp).2 d h1 h2 hd
  refine ⟨?_, ?_, ?_⟩
  · simp only [Nat.prime_def_minFac]
    decide +kernel
  · refine ⟨by rw [Nat.prime_def_minFac]; decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
    · exact certificate _ 40841 (by decide) (by decide +kernel) (by decide +kernel)
    · exact certificate _ 10211 (by decide) (by decide +kernel) (by decide +kernel)
  · refine ⟨by rw [Nat.prime_def_minFac]; decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
    · exact certificate _ 73783 (by decide) (by decide +kernel) (by decide +kernel)
    · exact certificate _ 2164273 (by decide) (by decide +kernel) (by decide +kernel)
