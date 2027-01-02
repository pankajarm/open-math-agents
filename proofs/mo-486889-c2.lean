import OMAStatements.S_mo_486889_c2
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

open OMA.S_mo_486889_c2 Finset

private lemma nilStep {R : Type} [CommRing R] (x h : R) (hh : h^2 = 0) (n : ℕ) :
    (x+h)^(n+1) = x^(n+1) + h*x^n*((n:R)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      _ = x^(n+2) + h*x^(n+1)*((n:R)+1+1) + h^2*x^n*((n:R)+1) := by ring
      _ = _ := by rw [hh]; ring

theorem OMA.solution : type_of% @OMA.S_mo_486889_c2.main := by
  intro R M instR instM instSM hu A v
  choose u h using hu
  let a : ℕ → M := Nat.rec v (fun n w => u n • A w)
  have recA (n : ℕ) : ((n:R)+1) • a (n+1) = A (a n) := by
    change ((n:R)+1) • u n • A (a n) = _
    rw [smul_smul, h, one_smul]
  refine ⟨a, ⟨rfl, recA, ?_⟩, ?_⟩
  · intro n x t hx ht
    refine ⟨?_, ?_⟩
    · rw [nilStep x t ht (n+1), pow_succ x (n+1), hx]
      simp
    · have hs : jet a (n+1) x = jet a n x := by
        unfold jet
        rw [sum_range_succ, hx, zero_smul, add_zero]
      have inc (i : ℕ) : (x+t)^(i+1) • a (i+1) =
          x^(i+1) • a (i+1) + t • A (x^i • a i) := by
        rw [nilStep x t ht, add_smul, mul_smul, recA, mul_smul, map_smul]
      conv => rhs; lhs; rw [← hs]
      unfold jet
      rw [sum_range_succ', sum_range_succ' (fun i => x^i • a i) (n+1)]
      simp only [inc, pow_zero, one_smul, sum_add_distrib, map_sum]
      rw [add_right_comm]
      let L : M →+ M := ⟨⟨fun z => t • z, smul_zero t⟩, smul_add t⟩
      exact congrArg (_ + ·) (map_sum L (fun i => A (x^i • a i)) (range (n+1))).symm
  · rintro b ⟨hb, hrec, _⟩
    funext n
    induction n with
    | zero => exact hb
    | succ n ih =>
      calc
        b (n+1) = u n • (((n:R)+1) • b (n+1)) := by
          rw [smul_smul, mul_comm, h, one_smul]
        _ = a (n+1) := by rw [hrec, ih]
