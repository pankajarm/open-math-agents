import OMAStatements.S_mo_461981_c2
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.LinearMap.End

open OMA.S_mo_461981_c2

private lemma eigen (J : Pairing) (f : Module.End ℤ Lattice) (v : Lattice)
    (h : CommutesPower J f v) (i : Fin 6) (hi : v i = 1) :
    ∃ z : ℤ, f v = z • v := by
  obtain ⟨m, hm, comm⟩ := h
  obtain ⟨x, hx⟩ := J.surjective (LinearMap.proj i)
  have h1 : J x v = 1 := by rw [hx]; exact hi
  have c := comm x
  rw [map_add, map_smul, h1, mul_one, mul_smul] at c
  refine ⟨J (f x) v, ?_⟩
  funext j
  have h' := congrFun (add_left_cancel c) j
  exact mul_left_cancel₀ hm (by simpa only [Pi.smul_apply, smul_eq_mul] using h')

theorem OMA.solution : type_of% @OMA.S_mo_461981_c2.main := by
  intro R _ ρ inj J axes sums
  constructor
  · intro m n h
    change (m : R) = n at h
    have eq := congrArg ρ h
    rw [map_intCast, map_intCast] at eq
    have atZero := congrArg (fun f : Module.End ℤ Lattice => f (basis 0) 0) eq
    simpa [basis] using atZero
  intro a
  choose z hz using fun i => eigen J (ρ a) (basis i) (axes a i) i (by simp [basis])
  have constant (i : Fin 6) : z i = z 0 := by
    by_cases hi : i = 0
    · rw [hi]
    obtain ⟨b, hb⟩ := eigen J (ρ a) (basis 0 + basis i) (sums a i hi) 0
      (by simp [basis, Ne.symm hi])
    rw [map_add, hz, hz] at hb
    have h0 : z 0 = b := by
      simpa [basis, Pi.single_apply, hi, Ne.symm hi] using congrFun hb 0
    have h1 : z i = b := by
      simpa [basis, Pi.single_apply, hi, Ne.symm hi] using congrFun hb i
    exact h1.trans h0.symm
  refine ⟨z 0, inj ?_⟩
  change ρ ((z 0 : ℤ) : R) = ρ a
  rw [map_intCast]
  apply LinearMap.pi_ext
  intro i x
  have hx : Pi.single i x = x • basis i := by
    funext j
    by_cases h : j = i <;> simp [basis, h]
  rw [hx, map_smul, map_smul, Module.End.intCast_apply, hz, constant i]
