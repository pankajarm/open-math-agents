import OMAStatements.S_mo_495297
import Mathlib

namespace OMA.S_mo_495297

open Polynomial

private lemma disproof_aux : ¬ (∀ p : ℚ[X], 1 ≤ p.natDegree → ∀ b : ℂ, b ∉ critVal p →
    Nonempty (monodromyGroup p b ≃* p.Gal)) := by
  intro hall
  let p : ℚ[X] := X ^ 2
  have hdeg : 1 ≤ p.natDegree := by simp [p]
  have hpc : pc p = X ^ 2 := by simp [pc, p]
  have heval : ∀ w : ℂ, (pc p).eval w = w ^ 2 := fun w => by rw [hpc]; simp
  have hcrit : (1 : ℂ) ∉ critVal p := by
    rintro ⟨z, hdz, hev⟩
    rw [hpc] at hdz
    rw [heval] at hev
    simp only [derivative_pow, Nat.cast_ofNat, derivative_X, mul_one,
      eval_mul, eval_X, eval_pow] at hdz
    have hz : z = 0 := by
      have h1 : z ^ (2 - 1) = 0 := (mul_eq_zero.mp hdz).resolve_left (by norm_num)
      simpa using h1
    rw [hz] at hev
    norm_num at hev
  obtain ⟨e⟩ := hall p hdeg (1 : ℂ) hcrit
  have hgal_sub : Subsingleton p.Gal := by
    change Subsingleton (p.SplittingField ≃ₐ[ℚ] p.SplittingField)
    refine ⟨fun φ ψ => ?_⟩
    apply AlgEquiv.ext
    intro x
    have hadj : Algebra.adjoin ℚ (p.rootSet p.SplittingField) = ⊤ :=
      Polynomial.SplittingField.adjoin_rootSet p
    have hmem : x ∈ Algebra.adjoin ℚ (p.rootSet p.SplittingField) := by
      rw [hadj]
      trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
    · intro r hr
      have hr0 : aeval r p = 0 := (mem_rootSet.mp hr).2
      simp only [p, map_pow, aeval_X] at hr0
      have hrz : r = 0 := eq_zero_of_pow_eq_zero hr0
      rw [hrz, map_zero, map_zero]
    · intro q
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
    · intro a b _ _ ha hb
      rw [map_add, map_add, ha, hb]
    · intro a b _ _ ha hb
      rw [map_mul, map_mul, ha, hb]
  let z1 : Fiber p 1 := ⟨1, by rw [heval]; norm_num⟩
  let negF : Fiber p 1 → Fiber p 1 := fun z => ⟨-z.1, by
    have hz := z.2
    rw [heval] at hz ⊢
    simpa [neg_sq] using hz⟩
  let σ : Equiv.Perm (Fiber p 1) :=
    { toFun := negF
      invFun := negF
      left_inv := fun z => Subtype.ext (neg_neg z.1)
      right_inv := fun z => Subtype.ext (neg_neg z.1) }
  have hσ_ne : σ ≠ 1 := by
    intro h
    have h1 := congrArg (fun f : Equiv.Perm (Fiber p 1) => (f z1).1) h
    simp only [σ, negF, Equiv.coe_fn_mk, Equiv.Perm.one_apply, z1] at h1
    norm_num at h1
  have hσ_mono : IsMonodromy p 1 σ := by
    let γ : Path (1 : ℂ) 1 :=
      { toFun := fun t => Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by
          simp only [Set.Icc.coe_one, Complex.ofReal_one, mul_one]
          exact Complex.exp_two_pi_mul_I }
    refine ⟨γ, ?_, ?_⟩
    · intro t ⟨z, hdz, hev⟩
      rw [hpc] at hdz
      rw [heval] at hev
      simp only [derivative_pow, Nat.cast_ofNat, derivative_X, mul_one,
        eval_mul, eval_X, eval_pow] at hdz
      have hz : z = 0 := by
        have h1 : z ^ (2 - 1) = 0 := (mul_eq_zero.mp hdz).resolve_left (by norm_num)
        simpa using h1
      rw [hz, zero_pow (by norm_num)] at hev
      exact Complex.exp_ne_zero _ hev.symm
    · intro z
      let Γ : Path z.1 (σ z).1 :=
        { toFun := fun t => z.1 * Complex.exp (Real.pi * Complex.I * (t : ℝ))
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by
            simp only [Set.Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I,
              mul_neg, mul_one]
            rfl }
      refine ⟨Γ, fun t => ?_⟩
      rw [heval]
      simp only [Γ, γ, Path.coe_mk_mk, mul_pow, ← Complex.exp_nat_mul]
      have hz2 : z.1 ^ 2 = 1 := by
        have hz := z.2
        rw [heval] at hz
        exact hz
      rw [hz2, one_mul]
      congr 1
      push_cast
      ring
  have hσ_mem : σ ∈ monodromyGroup p 1 := Subgroup.subset_closure hσ_mono
  have heq : (⟨σ, hσ_mem⟩ : monodromyGroup p 1) = 1 :=
    e.injective (Subsingleton.elim _ _)
  exact hσ_ne (congrArg Subtype.val heq)

end OMA.S_mo_495297

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495297.main) := OMA.S_mo_495297.disproof_aux
