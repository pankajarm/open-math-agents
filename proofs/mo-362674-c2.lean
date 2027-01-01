import OMAStatements.S_mo_362674_c2
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_362674_c2

private theorem coord {R K : Type} [CommRing R] [Field K] [DecidableEq K]
    (g : R × R →+* K) (a b : R) :
    g (a,b) = if g (1,0) = 0 then g (b,b) else g (a,a) := by
  let e : R × R := (1,0)
  let f : R × R := (0,1)
  have hsum : g e + g f = 1 := by
    rw [← map_add, show e + f = 1 by ext <;> simp [e, f], map_one]
  split
  next h =>
    have hf : g f ≠ 0 := by
      rw [show g e = 0 from h, zero_add] at hsum
      rw [hsum]
      exact one_ne_zero
    apply mul_left_cancel₀ hf
    rw [← map_mul, ← map_mul]
    congr 1
    ext <;> simp [f]
  next h =>
    apply mul_left_cancel₀ h
    rw [← map_mul, ← map_mul]
    congr 1
    ext <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_362674_c2.main := by
  classical
  intro R S K _ _ _ i j x hx
  have uniq : ∀ y z : S × S →+* K,
      ((∀ s, y (s,s) = j s) ∧ ∀ a b, y (i a,i b) = x (a,b)) →
      ((∀ s, z (s,s) = j s) ∧ ∀ a b, z (i a,i b) = x (a,b)) → y = z := by
    intro y z hy hz
    have h : y (1,0) = z (1,0) := by
      simpa using (hy.2 1 0).trans (hz.2 1 0).symm
    apply RingHom.ext
    rintro ⟨a,b⟩
    rw [coord y a b, coord z a b, h, hy.1, hy.1, hz.1, hz.1]
  by_cases h : x (1,0) = 0
  · let y := j.comp (RingHom.snd S S)
    have hy : (∀ s, y (s,s) = j s) ∧ ∀ a b, y (i a,i b) = x (a,b) := by
      refine ⟨fun s => rfl, ?_⟩
      intro a b
      rw [coord x a b, if_pos h, hx]
      rfl
    exact ⟨y, hy, fun z hz => uniq z y hz hy⟩
  · let y := j.comp (RingHom.fst S S)
    have hy : (∀ s, y (s,s) = j s) ∧ ∀ a b, y (i a,i b) = x (a,b) := by
      refine ⟨fun s => rfl, ?_⟩
      intro a b
      rw [coord x a b, if_neg h, hx]
      rfl
    exact ⟨y, hy, fun z hz => uniq z y hz hy⟩
