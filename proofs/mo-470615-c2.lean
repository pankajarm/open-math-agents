import OMAStatements.S_mo_470615_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_470615_c2

private theorem step {n : ℕ} (A : M n) (i j : Fin n × Fin n) :
    (bell n * first A) i j = if i.1 = i.2 then (n:ℂ)⁻¹ * A j.2 j.1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : i.1 = i.2
  · simp [first,bell,h,ite_mul,mul_ite]
  · simp [first,bell,h]

private theorem compress {n : ℕ} (A : M n) :
    bell n * first A * bell n = tr A • bell n := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Fintype.sum_prod_type]
  simp only [step, smul_eq_mul]
  by_cases h : i.1 = i.2
  · by_cases g : j.1 = j.2
    · simp [bell,h,g,mul_ite, ← Finset.sum_mul, ← Finset.mul_sum, tr, div_eq_mul_inv]
      ring_nf
      simp
    · simp [bell,g]
  · simp [bell,h]

theorem OMA.solution : type_of% @OMA.S_mo_470615_c2.main := by
  intro n hn R _ _ _ _ ι τ hi hm hs ht p
  have hne : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have e : bell n = 0 := hi (h.trans (map_zero ι).symm)
    let i : Fin n := ⟨0,hn⟩
    have eq := congrArg (fun A : PairM n => A (i,i) (i,i)) e
    simp [bell,hne] at eq
  · dsimp only [p]
    rw [hs]
    congr 1
    ext i j
    by_cases h : i.1 = i.2 <;> by_cases g : j.1 = j.2 <;> simp [bell,h,g]
  · dsimp only [p]
    rw [← hm]
    congr 1
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases h : i.1 = i.2
    · by_cases g : j.1 = j.2
      · simp [bell,h,g,ite_mul,mul_ite]
        field_simp
      · simp [bell,g]
    · simp [bell,h]
  · intro A
    dsimp only [p]
    rw [← hm, ← hm, compress, map_smul, ht]
