import OMAStatements.S_mo_325561_c2
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

open OMA.S_mo_325561_c2

theorem OMA.solution : type_of% @OMA.S_mo_325561_c2.main := by
  intro U _ _ e f h V _ _ _ ρ m hm prim hf ef
  obtain ⟨v, hv, ev, hvwt⟩ := prim true
  let w (n : ℕ) := ρ true (f ^ n) v
  let wt (n : ℕ) : ℂ := -(m : ℂ) - 1 - 2 * n
  have ws (n) : w (n+1) = ρ true f (w n) := by
    simp only [w, pow_succ', map_mul, Module.End.mul_apply]
  have w0 : w 0 = v := by simp [w]
  have wh (n) : ρ true h (w n) = wt n • w n := by
    induction n with
    | zero => simpa [w0, wt] using hvwt
    | succ n ih =>
      rw [ws, hf, ih, map_smul, ← sub_smul]
      congr 1
      unfold wt
      push_cast
      ring
  have we (n : ℕ) :
      ρ true e (w (n+1)) = (-((n:ℂ)+1) * (m+n+1 : ℂ)) • w n := by
    induction n with
    | zero =>
      rw [ws, ef, w0, ev, map_zero, zero_add]
      rw [hvwt]
      congr 1
      simp only [ite_true, Nat.cast_zero]
      ring
    | succ n ih =>
      rw [ws (n+1), ef, ih, map_smul, ← ws, wh, ← add_smul]
      congr 1
      unfold wt
      push_cast
      ring
  have nz (n) : w n ≠ 0 := by
    induction n with
    | zero => rwa [w0]
    | succ n ih =>
      intro hn
      have he := we n
      rw [hn, map_zero] at he
      have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h2 : (m : ℂ) + n + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m+n)
      exact (smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1) h2) ih) he.symm
  have wtinj : Function.Injective wt := by
    intro i j hij
    unfold wt at hij
    exact_mod_cast mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (sub_right_inj.mp hij)
  have li : LinearIndependent ℂ w :=
    (ρ true h).eigenvectors_linearIndependent' wt wtinj w
      (fun n => ⟨Module.End.mem_eigenspace_iff.mpr (wh n), nz n⟩)
  have ne : {a : U | ρ false a = 0} ≠ {a : U | ρ true a = 0} := by
    intro eq
    have ld : LinearIndependent ℂ (fun n : ℕ => ρ false (f^n)) := by
      rw [linearIndependent_iff']
      intro s c hc
      have mem : ∑ i ∈ s, c i • f ^ i ∈ {a : U | ρ false a = 0} := by
        simpa [Set.mem_ofPred_eq, map_sum] using hc
      rw [eq] at mem
      change ρ true (∑ i ∈ s, c i • f ^ i) = 0 at mem
      apply (linearIndependent_iff'.mp li) s c
      simpa [map_sum, LinearMap.sum_apply, w] using DFunLike.congr_fun mem v
    exact Infinite.not_finite ld.finite_of_isNoetherian
  have no : ¬ reach true false := by
    have all (x y : Bool) (a : reach x y) : x = true → y = true := by
      induction a with
      | refl => exact id
      | @tail z t _ h _ =>
        cases t
        · exact False.elim (h rfl)
        · exact fun _ => rfl
    exact fun h => Bool.noConfusion (all true false h rfl)
  intro x y
  cases x <;> cases y
  · exact ⟨fun _ => ⟨.refl, .refl⟩, fun _ => rfl⟩
  · exact ⟨fun h => False.elim (ne h), fun h => False.elim (no h.2)⟩
  · exact ⟨fun h => False.elim (ne h.symm), fun h => False.elim (no h.1)⟩
  · exact ⟨fun _ => ⟨.refl, .refl⟩, fun _ => rfl⟩
