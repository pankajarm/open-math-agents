import OMAStatements.S_arxiv_2212_12198_c2
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Field.Defs

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12198_c2.main := by
  intro k A _ _ d Z deg c π hZ hker hc hC hmul hgen
  obtain ⟨x, hx, hπ⟩ := hgen
  let F := eval₂RingHom' c x (fun a => hc a x)
  have fc : ∀ a, F (C a) = c a := by
    intro a
    change (C a).eval₂ c x = c a
    exact eval₂_C _ _
  have fx : F X = x := by
    change X.eval₂ c x = x
    exact eval₂_X _ _
  have sectionEq (p : k[X]) : π (F p) = p := by
    refine Polynomial.induction_on' p ?_ ?_
    · intro p q hp hq
      rw [map_add, map_add, hp, hq]
    · intro n a
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, fc, fx, map_mul, map_pow,
        (hC a).1, hπ]
  refine ⟨F, fc, sectionEq, ?_, ?_, ?_⟩
  · intro n a
    induction n with
    | zero =>
      rw [pow_zero, mul_one, fc, Nat.mul_zero]
      exact (hC a).2
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, map_mul, fx, Nat.mul_succ]
      exact hmul _ _ _ _ ih hx
  · exact fun p => (hZ _).mp (F p).property
  · intro z hz
    let u : Z := ⟨z, (hZ _).mpr hz⟩
    refine ⟨π u, ?_, ?_⟩
    · apply (hker (u - F (π u))).mp
      rw [map_sub, sectionEq, sub_self]
    · intro q hq
      have h := (hker (u - F q)).mpr hq
      rw [map_sub, sectionEq, sub_eq_zero] at h
      exact h.symm
