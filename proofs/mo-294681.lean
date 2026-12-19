import OMAStatements.S_mo_294681
import Mathlib

namespace OMA.W3007

open OMA.S_mo_294681

noncomputable def sigHom : Plane →ₐ[K] Plane :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then MvPolynomial.X 0 else
    MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2)

theorem sigHom_X0 : sigHom (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [sigHom]

theorem sigHom_X1 : sigHom (MvPolynomial.X 1) = MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 := by
  simp [sigHom]

theorem two_eq_zero_K : (2 : K) = 0 := rfl

theorem sigHom_sq : sigHom.comp sigHom = AlgHom.id K Plane := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [sigHom_X0]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply]
    show sigHom (sigHom (MvPolynomial.X 1)) = MvPolynomial.X 1
    rw [sigHom_X1, map_add, map_pow, sigHom_X1, sigHom_X0]
    have : (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 ^ 2 : Plane) = 0 :=
      CharTwo.add_self_eq_zero _
    rw [add_assoc, this, add_zero]

noncomputable def sig : Plane ≃ₐ[K] Plane :=
  AlgEquiv.ofAlgHom sigHom sigHom sigHom_sq sigHom_sq

theorem sig_mul_self : sig * sig = 1 := by
  apply AlgEquiv.ext
  intro a
  show sigHom (sigHom a) = a
  have := congrArg (fun f : Plane →ₐ[K] Plane => f a) sigHom_sq
  simpa using this

noncomputable def rho : G →* (Plane ≃ₐ[K] Plane) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else sig
  map_one' := by simp
  map_mul' := by
    intro a b
    have ha : ∀ x : K, x = 0 ∨ x = 1 := by decide
    rw [toAdd_mul]
    rcases ha (Multiplicative.toAdd a) with h1 | h1 <;>
      rcases ha (Multiplicative.toAdd b) with h2 | h2 <;> rw [h1, h2]
    · simp
    · simp
    · simp
    · have : (1 + 1 : K) = 0 := rfl
      rw [this]
      simp [sig_mul_self]

theorem rho_gen : rho (Multiplicative.ofAdd 1) = sig := by
  show (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : K)) = 0 then 1 else sig) = sig
  rw [if_neg (by decide)]

/-! The test ring `K[t]/(t^3)` and its square-zero ideal `(t^2)`. -/

abbrev Kp := Polynomial K

noncomputable def J3 : Ideal Kp := Ideal.span {Polynomial.X ^ 3}

abbrev Bq := Kp ⧸ J3

noncomputable def tB : Bq := Ideal.Quotient.mk J3 Polynomial.X

theorem tB_cube : tB ^ 3 = 0 := by
  rw [tB, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem tB_sq_ne : tB ^ 2 ≠ 0 := by
  rw [tB, ← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, J3, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff]
  intro h
  have := h 2 (by norm_num)
  simp at this

noncomputable def Jt : Ideal Bq := Ideal.span {tB ^ 2}

theorem Jt_sq : Jt ^ 2 = ⊥ := by
  rw [Jt, Ideal.span_singleton_pow, ← pow_mul, Ideal.span_singleton_eq_bot]
  rw [show 2 * 2 = 3 + 1 by norm_num, pow_add, tB_cube, zero_mul]

theorem Jt_nil : IsNilpotent Jt := ⟨2, Jt_sq⟩

theorem sq_of_congr (b : Bq) (hb : b - tB ∈ Jt) : b ^ 2 = tB ^ 2 := by
  rw [Jt, Ideal.mem_span_singleton'] at hb
  obtain ⟨c, hc⟩ := hb
  have hb' : b = tB + c * tB ^ 2 := by rw [hc]; ring
  rw [hb']
  have e : (tB + c * tB ^ 2) ^ 2 = tB ^ 2 + tB ^ 3 * (2 * c + c ^ 2 * tB) := by ring
  rw [e, tB_cube, zero_mul, add_zero]

theorem tB_not_mem : tB ∉ Jt := by
  intro h
  rw [Jt, Ideal.mem_span_singleton'] at h
  obtain ⟨c, hc⟩ := h
  apply tB_sq_ne
  have : tB ^ 2 = c * tB ^ 3 := by
    calc tB ^ 2 = tB * tB := by ring
      _ = (c * tB ^ 2) * tB := by rw [hc]
      _ = c * tB ^ 3 := by ring
  rw [this, tB_cube, mul_zero]

noncomputable def psi : Plane →ₐ[K] Bq ⧸ Jt :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Ideal.Quotient.mk Jt tB else 0)

theorem psi_X0 : psi (MvPolynomial.X 0) = Ideal.Quotient.mk Jt tB := by
  simp [psi]

theorem psi_sig : psi.comp sigHom = psi := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [sigHom_X0]
  · show psi (sigHom (MvPolynomial.X 1)) = psi (MvPolynomial.X 1)
    rw [sigHom_X1, map_add, map_pow, psi_X0]
    have : (Ideal.Quotient.mk Jt tB) ^ 2 = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [this, add_zero]

theorem fixed_le_ker : fixedIdeal sig ≤ RingHom.ker psi := by
  rw [fixedIdeal, Ideal.span_le]
  rintro _ ⟨a, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub]
  have : psi (sig a) = psi a := by
    show psi (sigHom a) = psi a
    have := congrArg (fun f : Plane →ₐ[K] Bq ⧸ Jt => f a) psi_sig
    simpa using this
  rw [this, sub_self]

noncomputable def gq : fixedRing sig →ₐ[K] Bq ⧸ Jt :=
  Ideal.Quotient.liftₐ (fixedIdeal sig) psi (fun _ ha => RingHom.mem_ker.1 (fixed_le_ker ha))

noncomputable def xbar : fixedRing sig := Ideal.Quotient.mk (fixedIdeal sig) (MvPolynomial.X 0)

theorem gq_xbar : gq xbar = Ideal.Quotient.mk Jt tB := by
  exact psi_X0

theorem xbar_sq : xbar ^ 2 = 0 := by
  rw [xbar, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  have : (MvPolynomial.X 0 ^ 2 : Plane) = sig (MvPolynomial.X 1) - MvPolynomial.X 1 := by
    show _ = sigHom (MvPolynomial.X 1) - MvPolynomial.X 1
    rw [sigHom_X1]; ring
  rw [this]
  exact Ideal.subset_span ⟨_, rfl⟩

theorem xbar_ne : xbar ≠ 0 := by
  intro h
  have := gq_xbar
  rw [h, map_zero] at this
  exact tB_not_mem ((Ideal.Quotient.eq_zero_iff_mem).1 this.symm)

theorem not_reduced : ¬ IsReduced (fixedRing sig) := by
  intro hr
  exact xbar_ne (hr.eq_zero xbar ⟨2, xbar_sq⟩)

theorem not_smooth : ¬ Algebra.Smooth K (fixedRing sig) := by
  intro hs
  have := hs.formallySmooth
  let L := Algebra.FormallySmooth.lift Jt Jt_nil gq
  have h1 : Ideal.Quotient.mk Jt (L xbar) = Ideal.Quotient.mk Jt tB := by
    rw [Algebra.FormallySmooth.mk_lift, gq_xbar]
  rw [Ideal.Quotient.eq] at h1
  have h2 := sq_of_congr (L xbar) h1
  rw [← map_pow, xbar_sq, map_zero] at h2
  exact tB_sq_ne h2.symm

end OMA.W3007

theorem OMA.solution : type_of% @OMA.S_mo_294681.main := by
  refine ⟨OMA.W3007.rho, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OMA.W3007.rho_gen]; exact OMA.W3007.sigHom_X0
  · rw [OMA.W3007.rho_gen]; exact OMA.W3007.sigHom_X1
  · exact ⟨inferInstance, inferInstance⟩
  · infer_instance
  · rw [OMA.W3007.rho_gen]; exact OMA.W3007.not_smooth
  · rw [OMA.W3007.rho_gen]; exact OMA.W3007.not_reduced
