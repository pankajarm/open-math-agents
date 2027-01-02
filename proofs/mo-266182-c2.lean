import OMAStatements.S_mo_266182_c2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_266182_c2

open Finsupp
variable {R : Type} [CommRing R]

private theorem forward (f g : R) : rel f g ≤ LinearMap.ker (reduceXY f g) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,e|e⟩ <;> subst_vars <;>
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,sub_eq_zero] <;>
    simp [reduceXY,linearCombination_single,smul_single,Nat.add_mod_right,
      Nat.add_div_right _ (by decide : 0 < 2),Nat.add_div_right _ (by decide : 0 < 3),
      pow_succ] <;> congr 1 <;> ring

private theorem back (f g : R) (p : Small R) : reduceXY f g (liftXY p) = p := by
  induction p using Finsupp.induction with
  | zero => simp
  | single_add u c p _ _ ih =>
    obtain ⟨i,j⟩ := u
    rw [map_add,map_add,ih]
    simp [liftXY,reduceXY,linearCombination_single,smul_single,
      Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,
      Nat.div_eq_of_lt i.isLt,Nat.div_eq_of_lt j.isLt]

private theorem basis (f g : R) (q : ℕ) (i j : ℕ) (eq : i+j = q) :
    let p := single (i,j) (1:R)
    p - liftXY (reduceXY f g p) ∈ rel f g := by
  have step (x y : Poly R) (c : R) (e : x-c • y ∈ rel f g)
      (h : y - liftXY (reduceXY f g y) ∈ rel f g) :
      x - liftXY (reduceXY f g x) ∈ rel f g := by
    have t := LinearMap.mem_ker.mp (forward f g e)
    rw [map_sub,map_smul,sub_eq_zero] at t
    rw [t,map_smul]
    have a := (rel f g).add_mem e ((rel f g).smul_mem c h)
    rwa [smul_sub,sub_add_sub_cancel] at a
  induction q using Nat.strong_induction_on generalizing i j with
  | h q ih =>
    by_cases a : 2 ≤ i
    · obtain ⟨k,rfl⟩ : ∃ k, i = k+2 := ⟨i-2,by omega⟩
      apply step _ _ f _ (ih (k+j) (by omega) k j rfl)
      simp only [smul_single,smul_eq_mul,mul_one]
      exact Submodule.subset_span ⟨k,j,Or.inl rfl⟩
    by_cases b : 3 ≤ j
    · obtain ⟨k,rfl⟩ : ∃ k, j = k+3 := ⟨j-3,by omega⟩
      apply step _ _ g _ (ih (i+k) (by omega) i k rfl)
      simp only [smul_single,smul_eq_mul,mul_one]
      exact Submodule.subset_span ⟨i,k,Or.inr rfl⟩
    have hi : i < 2 := by omega
    have hj : j < 3 := by omega
    simp [reduceXY,liftXY,linearCombination_single,
      Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj]

private theorem kernel (f g : R) : LinearMap.ker (reduceXY f g) = rel f g := by
  refine le_antisymm ?_ (forward f g)
  intro p hp
  have a (x : Poly R) : x-liftXY (reduceXY f g x) ∈ rel f g := by
    induction x using Finsupp.induction with
    | zero => simp
    | single_add u c x _ _ ih =>
      obtain ⟨i,j⟩ := u
      have b := (rel f g).smul_mem c (basis f g (i+j) i j rfl)
      simp only [smul_sub,← map_smul,smul_single,smul_eq_mul,mul_one] at b
      rw [map_add,map_add,add_sub_add_comm]
      exact (rel f g).add_mem b ih
  simpa [LinearMap.mem_ker.mp hp] using a p

private theorem smooth {K : Type} [Field K] [CharZero K]
    (t x y z w : K) (ht : t ≠ 0) (h : locus t x y z w)
    (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) :
    ∀ a b : K, a*2*x = 0 → b*3*y^2 = 0 →
      a*t*w + b*t*3*z^2 = 0 → a*t*z + b*t*3*w^2 = 0 →
      a = 0 ∧ b = 0 := by
  have imp (hz : z = 0) (hw : w = 0) : False := by
    simp [locus,hz,hw] at h
    simp [h.1,h.2,hz,hw] at hn
  intro a b hx hy hu hv
  rcases h with ⟨h1,h2⟩
  by_cases ha : a = 0
  · refine ⟨ha,?_⟩
    by_contra hb
    simp [ha,hb,ht] at hu hv
    exact imp hu hv
  by_cases hb : b = 0
  · simp [hb,ha,ht] at hu hv
    exact False.elim (imp hv hu)
  simp [ha] at hx
  simp [hb] at hy
  simp [hx,ht] at h1
  rcases h1 with e|e
  · simp [hy,e,ht] at h2
    exact False.elim (imp e h2)
  · simp [hy,e,ht] at h2
    exact False.elim (imp h2 e)

theorem OMA.solution : type_of% @OMA.S_mo_266182_c2.main := by
  refine ⟨fun _ _ f g => ⟨kernel f g,back f g⟩,?_,fun d h => by omega⟩
  intro K _ _
  refine ⟨⟨?_,?_⟩,?_,smooth⟩
  · rw [← kernel,LinearMap.mem_ker]
    simp [reduceXY,linearCombination_single]
  · rw [← kernel,LinearMap.mem_ker]
    simp [reduceXY,linearCombination_single]
  · intro x y z w
    simp [locus]

