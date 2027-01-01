import OMAStatements.S_mo_152963_c2
import Mathlib

namespace CT152963
open OMA.S_mo_152963_c2

variable {m : ℕ} {S : Finset Nat.Primes}

lemma e_apply (i k : Idx m S) : (e i : H m S) k = if k = i then 1 else 0 := by
  rw [e, lp.single_apply]
  by_cases h : k = i
  · subst h; simp
  · simp [h]

lemma e_ne (i : Idx m S) : (e i : H m S) ≠ 0 := by
  intro h
  have := e_apply i i
  rw [h] at this
  simp at this

/-- Coordinatewise multiplication by unit complex numbers. -/
noncomputable def mulFun (c : Idx m S → ℂ) (hc : ∀ i, ‖c i‖ = 1) (v : H m S) : H m S :=
  ⟨fun i => c i * v i, (lp.memℓp v).mono' fun i => by rw [norm_mul, hc, one_mul]⟩

lemma mulFun_apply (c : Idx m S → ℂ) (hc : ∀ i, ‖c i‖ = 1) (v : H m S) (i : Idx m S) :
    mulFun c hc v i = c i * v i := rfl

noncomputable def diagU (c : Idx m S → ℂ) (hc : ∀ i, ‖c i‖ = 1) : H m S ≃ₗᵢ[ℂ] H m S where
  toFun := mulFun c hc
  invFun := mulFun (fun i => (c i)⁻¹) fun i => by rw [norm_inv, hc, inv_one]
  map_add' v w := by ext i; simp [mulFun_apply, mul_add]
  map_smul' a v := by ext i; simp [mulFun_apply, mul_left_comm]
  left_inv v := by
    ext i
    have : c i ≠ 0 := fun h => by simpa [h] using hc i
    simp [mulFun_apply, this]
  right_inv v := by
    ext i
    have : c i ≠ 0 := fun h => by simpa [h] using hc i
    simp [mulFun_apply, this]
  norm_map' v := by
    change ‖mulFun c hc v‖ = ‖v‖
    rw [lp.norm_eq_tsum_rpow (by simp), lp.norm_eq_tsum_rpow (by simp)]
    congr 1
    exact tsum_congr fun i => by rw [mulFun_apply, norm_mul, hc, one_mul]

lemma unit_of {α : Nat.Primes → Fin m → ℂ} {A : H m S ≃ₗᵢ[ℂ] H m S} (hA : IsSatake α A) (i : Idx m S) :
    ‖α i.1 i.2‖ = 1 := by
  have h := congrArg norm (hA i)
  rw [A.norm_map, norm_smul] at h
  have h0 : ‖(e i : H m S)‖ ≠ 0 := norm_ne_zero_iff.2 (e_ne i)
  field_simp at h
  exact h.symm

/-- An isometry that is diagonal on the basis is coordinatewise multiplication. -/
lemma coord {α : Nat.Primes → Fin m → ℂ} {A : H m S ≃ₗᵢ[ℂ] H m S} (hA : IsSatake α A) (v : H m S) (i : Idx m S) :
    (A v) i = α i.1 i.2 * v i := by
  have h := A.inner_map_map (e i) v
  rw [hA i, inner_smul_left] at h
  simp only [e] at h
  rw [lp.inner_single_left, lp.inner_single_left] at h
  simp only [RCLike.inner_apply, map_one, mul_one] at h
  have h1 : α i.1 i.2 * (starRingEnd ℂ) (α i.1 i.2) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unit_of hA i]; simp
  rw [← h, ← mul_assoc, h1, one_mul]

lemma eig {α : Nat.Primes → Fin m → ℂ} {A : H m S ≃ₗᵢ[ℂ] H m S} (hA : IsSatake α A) (z : ℂ) (v : H m S) :
    A v = z • v ↔ ∀ i : Idx m S, α i.1 i.2 ≠ z → v i = 0 := by
  constructor
  · intro h i hi
    have h1 : (A v) i = (z • v) i := by rw [h]
    rw [coord hA, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hi)
  · intro h
    ext i
    rw [coord hA, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : α i.1 i.2 = z
    · rw [hi]
    · rw [h i hi]; simp

end CT152963

open OMA.S_mo_152963_c2 CT152963 in
theorem OMA.solution : type_of% @OMA.S_mo_152963_c2.main := by
  intro m α
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · rw [Filter.eventually_cofinite] at h
    have hS : ∀ i : Idx m h.toFinset, ‖α i.1 i.2‖ = 1 := by
      rintro ⟨⟨p, hp⟩, j⟩
      rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hp
      exact hp j
    refine ⟨h.toFinset, diagU (fun i => α i.1 i.2) hS, fun i => ?_⟩
    ext k
    change α k.1 k.2 * (e i : H m _) k = (α i.1 i.2 • e i : H m _) k
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e_apply]
    split_ifs with hk
    · rw [hk]
    · simp
  · rintro ⟨S, A, hA⟩
    rw [Filter.eventually_cofinite]
    refine S.finite_toSet.subset fun p hp => ?_
    by_contra hpS
    exact hp fun j => unit_of hA (⟨p, hpS⟩, j)
  · intro S A hA
    refine ⟨fun z => ⟨?_, ?_⟩, eig hA, fun p x => ?_⟩
    · rintro ⟨v, hv, h⟩
      by_contra hc
      push Not at hc
      apply hv
      ext i
      exact (eig hA z v).1 h i (hc i)
    · rintro ⟨i, rfl⟩
      exact ⟨e i, e_ne i, hA i⟩
    · have : (1 - x • Matrix.of fun i j : Fin m => (A (e (p, j)) : H m S) (p, i)) =
          Matrix.diagonal fun j => 1 - α p j * x := by
        ext i j
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, coord hA, e_apply]
        by_cases h : i = j
        · subst h; simp [mul_comm]
        · simp [h]
      rw [this, Matrix.det_diagonal]
