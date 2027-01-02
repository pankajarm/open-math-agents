import OMAStatements.S_mo_456691_c2
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring

open OMA.S_mo_456691_c2

open Polynomial

private theorem orbit_coeff {k : Type*} [Field k] (p : Plane k) (n : ℕ) :
    (orbitMap k p).coeff n = p.coeff n * X ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial j a =>
    rw [orbitMap, coe_eval₂RingHom, eval₂_monomial, act, zero_add, mul_pow,
      ← mul_assoc, ← map_pow, ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = j
    · subst j
      simp
    · simp [h, Ne.symm h]

private theorem origin_stable {k : Type*} [Field k] (p : Plane k) :
    atOrigin k (orbitMap k p) = atOrigin k p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [orbitMap, atOrigin, special, act, eval₂_mul, eval₂_pow]

theorem OMA.solution : type_of% @OMA.S_mo_456691_c2.main := by
  constructor
  · intro B _ t g h y
    unfold act
    constructor
    · simp
    · ring
  intro k _
  have ht : orbitMap k (C (X : k[X])) = C X := by simp [orbitMap]
  have hy : orbitMap k X = C X * X := by simp [orbitMap, act]
  have inj : Function.Injective (orbitMap k) := by
    intro p q he
    apply Polynomial.ext
    intro n
    have h := congrArg (fun r : Plane k => r.coeff n) he
    change (orbitMap k p).coeff n = (orbitMap k q).coeff n at h
    rw [orbit_coeff, orbit_coeff] at h
    exact mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) h
  have generic : inOrbit (⊥ : Ideal (Plane k)) :=
    ⟨⊥, Ideal.bot_prime, Ideal.comap_bot_of_injective _ inj⟩
  have orig : inOrbit (RingHom.ker (atOrigin k)) := by
    refine ⟨_, RingHom.ker_isPrime (atOrigin k), ?_⟩
    ext p
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, origin_stable]
  have miss : ¬ inOrbit (RingHom.ker (special k)) := by
    rintro ⟨q, _, he⟩
    have h : C (X : k[X]) ∈ RingHom.ker (special k) := by simp [special, RingHom.mem_ker]
    rw [← he, Ideal.mem_comap, ht] at h
    have e : (X : Plane k) ∈ RingHom.ker (special k) := by
      rw [← he, Ideal.mem_comap, hy]
      exact q.mul_mem_right _ h
    simpa [special, RingHom.mem_ker] using e
  refine ⟨ht, hy, inj, generic, orig, miss, ?_⟩
  rintro ⟨U, Z, h⟩
  have hZ := ((h ⊥ Ideal.bot_prime).mp generic).1
  have hU := ((h _ (RingHom.ker_isPrime _)).mp orig).2
  apply miss
  apply (h _ (RingHom.ker_isPrime _)).mpr
  refine ⟨fun x hx => (bot_le : (⊥ : Ideal (Plane k)) ≤ _) (hZ hx), ?_⟩
  intro hsub
  apply hU
  intro x hx
  have hs := hsub hx
  change special k x = 0 at hs
  change (evalRingHom 0) (special k x) = 0
  rw [hs, map_zero]
