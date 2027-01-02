import OMAStatements.S_mo_289548_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi

open OMA.S_mo_289548_c2

theorem OMA.solution : type_of% @OMA.S_mo_289548_c2.main := by
  intro H ah mh e p M A inj p0 ps m0 ms a0 asucc
  have proj (x : H) : M (A x) = x + e x 0 • p := by
    apply inj
    funext n
    cases n with
    | zero => simp [m0, a0, asucc, p0]
    | succ n => simp [ms, asucc, ps]
  have scalar (T : H →ₗ[ℂ] H) (ht : commutes T M) (ha : commutes T A) :
      ∃ c : ℂ, ∀ x, T x = c • x := by
    let c := e (T p) 0
    have base (x : H) : e (T x) 0 = c * e x 0 := by
      have h := ht (A x)
      rw [ha, proj, proj, map_add, map_smul] at h
      have hh := congrArg (fun y => e y 0) (add_left_cancel h)
      simpa [p0, c, mul_comm] using hh.symm
    have coord (n : ℕ) (x : H) : e (T x) n = c * e x n := by
      induction n generalizing x with
      | zero => exact base x
      | succ n ih =>
        have h := ih (M x)
        rw [ht] at h
        cases n with
        | zero =>
          rw [m0, m0, base, mul_add] at h
          exact add_left_cancel h
        | succ n =>
          rw [ms, ms] at h
          exact h
    refine ⟨c, ?_⟩
    intro x
    apply inj
    funext n
    simpa using coord n x
  constructor
  · intro T
    constructor
    · exact fun h => scalar T h.1 h.2
    · rintro ⟨c, hc⟩
      constructor <;> intro x <;> rw [hc, hc, map_smul]
  · intro S T ht ha
    obtain ⟨c,hc⟩ := scalar T ht ha
    intro x
    rw [hc, hc, map_smul]
