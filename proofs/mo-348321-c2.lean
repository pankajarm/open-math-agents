import OMAStatements.S_mo_348321_c2
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat

namespace JacobianPeriods

variable {V : Type} [AddCommGroup V] [Module ℚ V] (P : AddSubgroup V)

private lemma clearPeriods {v : V} (h : v ∈ Submodule.span ℚ (P : Set V)) :
    ∃ n : ℕ, 0 < n ∧ n • v ∈ P := by
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨1,Nat.one_pos,by simpa using hx⟩
  | zero => exact ⟨1,Nat.one_pos,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,hm,hx⟩ := hx
    obtain ⟨n,hn,hy⟩ := hy
    refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
    rw [smul_add]
    apply P.add_mem
    · rw [Nat.mul_comm,mul_smul]
      exact P.nsmul_mem hx _
    · rw [mul_smul]
      exact P.nsmul_mem hy _
  | smul q x _ hx =>
    obtain ⟨m,hm,hx⟩ := hx
    refine ⟨m*q.den,Nat.mul_pos hm q.pos,?_⟩
    have hq : (q.den : ℚ) * q = q.num := by
      rw [mul_comm]
      exact ((div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q)).symm
    rw [Nat.mul_comm,mul_smul,smul_comm m q,← Nat.cast_smul_eq_nsmul ℚ,
      ← mul_smul,hq,Int.cast_smul_eq_zsmul]
    exact P.zsmul_mem hx _

end JacobianPeriods

open JacobianPeriods

theorem OMA.solution : type_of% @OMA.S_mo_348321_c2.main := by
  intro V Z _ _ _ P AJ lift hl
  have crit (z : Z) : (∃ n : ℕ, 0 < n ∧ n • AJ z = 0) ↔
      lift z ∈ Submodule.span ℚ (P : Set V) := by
    rw [← hl z]
    constructor
    · rintro ⟨n,hn,h⟩
      rw [← map_nsmul] at h
      have hx : n • lift z ∈ P := (QuotientAddGroup.eq_zero_iff _).mp h
      have mem : (n : ℚ) • lift z ∈ Submodule.span ℚ (P : Set V) := by
        rw [Nat.cast_smul_eq_nsmul]
        exact Submodule.subset_span hx
      have h' := (Submodule.span ℚ (P : Set V)).smul_mem (n : ℚ)⁻¹ mem
      rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')] at h'
    · intro h
      obtain ⟨n,hn,hx⟩ := clearPeriods P h
      refine ⟨n,hn,?_⟩
      rw [← map_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hx
  refine ⟨crit,?_⟩
  intro G _ _ ρ σ mulρ noInv equiv z fixed
  have avg : ∑ g : G, ρ g (lift z) = 0 := by
    apply noInv
    intro h
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => (mulρ h g (lift z)).symm)
  have kill : Fintype.card G • AJ z = 0 := by
    have e := congrArg (QuotientAddGroup.mk' P) avg
    simpa only [map_sum,equiv,fixed,map_zero,Finset.sum_const,Finset.card_univ] using e
  exact ⟨kill,(crit z).mp ⟨_,Fintype.card_pos,kill⟩⟩
