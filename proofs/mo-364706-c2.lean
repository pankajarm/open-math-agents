import OMAStatements.S_mo_364706_c2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_364706_c2.main := by
  intro K V _ _ _ F c cycles S
  have repeatFix (u : Module.End K V) (x : V) (h : u x = x) (m : ℕ) :
      (u ^ m) x = x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Module.End.mul_apply, h, ih]
  have periodic (x : V) (hx : x ∈ S) : ∃ n : ℕ, 0 < n ∧ (F ^ n) x = x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r,rfl⟩ := hx
      exact cycles r
    | zero => exact ⟨1, Nat.zero_lt_one, map_zero _⟩
    | add x y _ _ h k =>
      obtain ⟨m,hm,hx⟩ := h
      obtain ⟨n,hn,hy⟩ := k
      refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
      have sx : (F ^ (m*n)) x = x := by rw [pow_mul, repeatFix _ _ hx]
      have sy : (F ^ (m*n)) y = y := by rw [Nat.mul_comm, pow_mul, repeatFix _ _ hy]
      rw [map_add, sx, sy]
    | smul a x _ h =>
      obtain ⟨n,hn,hx⟩ := h
      exact ⟨n,hn,by rw [map_smul, hx]⟩
  have outside (μ : K) (hμ : ∀ n : ℕ, 0 < n → μ ^ n ≠ 1)
      (x : V) (e : F x = μ • x) (hx : x ∈ S) : x = 0 := by
    obtain ⟨n,hn,hfix⟩ := periodic x hx
    have eig (m : ℕ) : (F ^ m) x = μ ^ m • x := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, e, smul_smul, pow_succ]
    have h : (μ ^ n - 1) • x = 0 := by
      rw [sub_smul, one_smul, ← eig, hfix, sub_self]
    exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hμ n hn))
  constructor
  · intro μ hμ x hx y hy eq
    apply sub_eq_zero.mp
    apply outside μ hμ
    · rw [map_sub, show F x = _ from hx, show F y = _ from hy, smul_sub]
    · exact (Submodule.Quotient.eq S).mp eq
  · intro W _ _ A B T q α β a b _ inj action ha hb ea eb hμ
    have eig : F (T (a ⊗ₜ[K] b)) = (α * β / q) • T (a ⊗ₜ[K] b) := by
      rw [action, ea, eb, TensorProduct.smul_tmul_smul, map_smul, smul_smul,
          mul_comm (q⁻¹), div_eq_mul_inv]
    have no : T (a ⊗ₜ[K] b) ∉ S := by
      intro h
      have vanish := outside _ hμ _ eig h
      have null : a ⊗ₜ[K] b = 0 := inj (vanish.trans T.map_zero.symm)
      obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K ha
      obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one K hb
      have e := congrArg (TensorProduct.lift (f.smulRight g)) null
      simp [hf,hg] at e
    constructor
    · rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      exact no
    · intro top
      exact no (by rw [top]; trivial)
