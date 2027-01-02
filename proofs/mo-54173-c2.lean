import OMAStatements.S_mo_54173_c2
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_54173_c2

variable {t : ℕ}

private theorem incidences (x : Incidence t) :
    (∑ e, (valence x e : ℚ)) = 6*t := by
  have h : (∑ e, valence x e) = 6*t := by
    unfold valence
    rw [Finset.sum_comm]
    simp [x.six, mul_comm]
  exact_mod_cast h

private theorem bound (x : Incidence t) (k : ℕ) (hk : k ≠ 0) :
    tail x k < 3/(k:ℚ) := by
  have hpos : (0:ℚ) < x.v := by exact_mod_cast x.pos
  have kt : (0:ℚ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have tot : (0:ℚ) < x.v + t := add_pos_of_pos_of_nonneg hpos (Nat.cast_nonneg _)
  let d (e : Fin (x.v+t)) : ℚ := if 3+k ≤ valence x e then 1 else 0
  have edge (e : Fin (x.v+t)) : (k:ℚ)*d e + 3 ≤ valence x e := by
    unfold d
    split
    · rename_i h
      rw [mul_one, add_comm]
      exact_mod_cast h
    · rw [mul_zero, zero_add]
      exact_mod_cast (show 3 ≤ valence x e from x.link e)
  have all : (∑ e, ((k:ℚ)*d e + 3)) ≤ ∑ e, (valence x e : ℚ) :=
    Finset.sum_le_sum fun e _ => edge e
  rw [incidences, Finset.sum_add_distrib, ← Finset.mul_sum] at all
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add] at all
  change (∑ e, d e) / (x.v + t : ℚ) < 3/(k:ℚ)
  rw [div_lt_div_iff₀ tot kt]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_54173_c2.main := by
  intro t Ω inst ne X
  have avg (k : ℕ) (hk : k ≠ 0) : average (fun w => tail (X w) k) < 3/(k:ℚ) := by
    have h : (∑ w, tail (X w) k) < ∑ _w : Ω, (3/(k:ℚ)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ => bound (X w) k hk
    unfold average
    rw [div_lt_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Ω))]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using h
  refine ⟨?_, avg, ?_⟩
  · simp only [mean, incidences]
  · have h := avg 4 (by decide)
    norm_num at h
    linarith
