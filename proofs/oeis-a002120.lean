import OMAStatements.S_oeis_a002120
import Mathlib

namespace OMA.W213.A2120

def f (n : ℕ) : ℤ :=
  if _h : n ≤ 2 then (if n = 2 then -2 else 0) else
    (if Nat.Prime n then (-1 : ℤ) ^ (n + 1) * n else 0) - f (n - 2) +
      ∑ q ∈ ((Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q)).attach,
        f (n - q.1)
termination_by n
decreasing_by
  · omega
  have := (Finset.mem_filter.1 q.2).2.2
  omega

theorem f_spec (n : ℕ) (hn : 2 < n) :
    f n + f (n - 2) - (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), f (n - q)) =
      if Nat.Prime n then (-1 : ℤ) ^ (n + 1) * n else 0 := by
  rw [f]
  rw [dif_neg (by omega)]
  rw [Finset.sum_attach ((Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q))
    (fun q => f (n - q))]
  ring

theorem uniq (a b : ℕ → ℤ) (ha : OMA.S_oeis_a002120.IsA002120 a)
    (hb : OMA.S_oeis_a002120.IsA002120 b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : 2 < n
    · have e1 := ha.2.2.2 n hn
      have e2 := hb.2.2.2 n hn
      have hs : (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), a (n - q)) =
          ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), b (n - q) := by
        apply Finset.sum_congr rfl
        intro q hq
        have := (Finset.mem_filter.1 hq).2.2
        exact ih _ (by omega)
      rw [hs, ih (n - 2) (by omega)] at e1
      linarith
    · interval_cases n
      · rw [ha.1, hb.1]
      · rw [ha.2.1, hb.2.1]
      · rw [ha.2.2.1, hb.2.2.1]

end OMA.W213.A2120

theorem OMA.solution : type_of% @OMA.S_oeis_a002120.main := by
  refine ⟨OMA.W213.A2120.f, ⟨?_, ?_, ?_, ?_⟩, fun b hb => (OMA.W213.A2120.uniq _ _ ⟨?_, ?_, ?_, ?_⟩ hb).symm⟩
  all_goals first
    | (rw [OMA.W213.A2120.f]; simp)
    | exact fun n hn => OMA.W213.A2120.f_spec n hn
