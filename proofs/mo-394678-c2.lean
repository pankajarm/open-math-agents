import OMAStatements.S_mo_394678_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

open OMA.S_mo_394678_c2

theorem OMA.solution : type_of% @OMA.S_mo_394678_c2.main := by
  intro L h2 hd hg ε he N
  obtain ⟨M,hM⟩ := hg (max 20 (max (10*L 2) (L 2 / ε)))
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (max N (max 3 M))
  have q3 : 3 ≤ q := by omega
  have hcop : Nat.Coprime 2 q := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  refine ⟨q, by omega, hp, hcop, ?_⟩
  have hint := hM q (by omega)
  have ⟨h20,h10,hε⟩ := (show 20 < L q ∧ 10*L 2 < L q ∧ L 2 / ε < L q by
    simpa only [max_lt_iff] using hint)
  have hh := hd q (by omega)
  have pos : 0 < L (2*q) := by linarith
  have lt : L q / L (2*q) < 1 := (div_lt_iff₀ pos).mpr (by linarith)
  refine ⟨(le_div_iff₀ pos).mpr (by linarith), (lt_div_iff₀ pos).mpr ?_, lt, ?_⟩
  · nlinarith [(div_lt_iff₀ he).mp hε]
  · have hpi : 1 ≤ pi2 q := by
      apply Finset.card_pos.mpr
      exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        Nat.prime_two, Nat.mod_eq_of_lt (by omega)⟩⟩
    have rc : (1 : ℝ) ≤ pi2 q := by exact_mod_cast hpi
    have rq : (3 : ℝ) ≤ q := by exact_mod_cast q3
    have hcoef : 4 / (2-L q / L (2*q)) < 4 :=
      (div_lt_iff₀ (by linarith)).mpr (by linarith)
    calc
      _ < 5 * (2*(q : ℝ)) := by
        apply mul_lt_mul_of_pos_right _ (by linarith)
        linarith
      _ < ((q : ℝ)-1) * L (2*q) := by nlinarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ pos.le
        nlinarith
