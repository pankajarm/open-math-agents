import OMAStatements.S_mo_333528
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Roots

theorem W7_333528_mem (p : Polynomial ℝ) :
    (fun x : ℝ => p.eval x) ∈ OMA.S_mo_333528.C1 := by
  show ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => p.eval x)
  have h := Polynomial.contDiff_aeval (𝕜 := ℝ) p ((⊤ : ℕ∞) : WithTop ℕ∞)
  simpa [Polynomial.coe_aeval_eq_eval] using h

noncomputable def W7_333528_psi : Polynomial ℝ →ₗ[ℝ] OMA.S_mo_333528.C1 where
  toFun p := ⟨fun x => p.eval x, W7_333528_mem p⟩
  map_add' p q := by
    apply Subtype.ext
    funext x
    simp
  map_smul' c p := by
    apply Subtype.ext
    funext x
    simp

theorem W7_333528_deriv_self (p : Polynomial ℝ) (h : Polynomial.derivative p = p) : p = 0 := by
  have hdeg : p.natDegree = 0 := by
    by_contra hne
    have := Polynomial.natDegree_derivative_lt hne
    rw [h] at this
    exact lt_irrefl _ this
  have hC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have h2 := congrArg Polynomial.derivative hC
  rw [Polynomial.derivative_C, h] at h2
  exact h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333528.main) := by
  intro hfin
  let φ := (LinearMap.range OMA.S_mo_333528.d0).mkQ ∘ₗ W7_333528_psi
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hmem : W7_333528_psi p ∈ LinearMap.range OMA.S_mo_333528.d0 := by
      simpa [φ, Submodule.Quotient.mk_eq_zero] using hp
    obtain ⟨f, hf⟩ := LinearMap.mem_range.mp hmem
    have h1 : deriv f.1 = fun x => p.eval x := congrArg Subtype.val hf
    have h2 : deriv f.1 = f.1 := f.2.2
    have h3 : f.1 = fun x => p.eval x := h2.symm.trans h1
    have h4 : ∀ x, (Polynomial.derivative p).eval x = p.eval x := by
      intro x
      rw [← Polynomial.deriv]
      have := congrFun h1 x
      rw [h3] at this
      exact this
    exact W7_333528_deriv_self p (Polynomial.funext h4)
  have : FiniteDimensional ℝ (Polynomial ℝ) := FiniteDimensional.of_injective φ hinj
  have hfinN : Finite ℕ := Module.Finite.finite_basis (Polynomial.basisMonomials ℝ)
  exact not_finite ℕ
