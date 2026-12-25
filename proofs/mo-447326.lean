import OMAStatements.S_mo_447326

namespace OMA.S_mo_447326.Sol6

open PowerSeries

theorem key (k : Type) [Field k] (E : Type) [AddCommGroup E] [Module k E]
    [Module (PowerSeries k) E] [IsScalarTower k (PowerSeries k) E]
    [Module.Finite (PowerSeries k) E] (D : Derivation k (PowerSeries k) E) (f : PowerSeries k) :
    D f = (derivative k f) • D X := by
  set Φ : Derivation k (PowerSeries k) E :=
    D - (LinearMap.toSpanSingleton (PowerSeries k) E (D X)).compDer (derivative k) with hΦ
  have hΦa : ∀ g, Φ g = D g - (derivative k g) • D X := by
    intro g; simp [hΦ]
  have hX : Φ X = 0 := by rw [hΦa]; simp
  have hpoly : ∀ p : Polynomial k, Φ (p : PowerSeries k) = 0 := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.coe_C]
      have : (PowerSeries.C a : PowerSeries k) = algebraMap k (PowerSeries k) a := rfl
      rw [this, Derivation.map_algebraMap]
    | add p q hp hq => rw [Polynomial.coe_add, map_add, hp, hq, add_zero]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, Polynomial.coe_mul, Polynomial.coe_X, Derivation.leibniz, hX, h]
      simp
  have hpowX : ∀ m : ℕ, Φ (X ^ m) = 0 := by
    intro m
    have := hpoly (Polynomial.X ^ m)
    simpa [Polynomial.coe_pow, Polynomial.coe_X] using this
  have hmem : ∀ m : ℕ, Φ f ∈ ((Ideal.span {(X : PowerSeries k)}) ^ m • ⊤ : Submodule (PowerSeries k) E) := by
    intro m
    have hdvd : (X : PowerSeries k) ^ m ∣ f - (trunc m f : PowerSeries k) := by
      rw [X_pow_dvd_iff]
      intro i hi
      simp [coeff_trunc, hi]
    obtain ⟨g, hg⟩ := hdvd
    have hf : f = (trunc m f : PowerSeries k) + X ^ m * g := by rw [← hg]; ring
    rw [hf, map_add, hpoly, zero_add, Derivation.leibniz, hpowX, smul_zero, add_zero]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m) trivial
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := E) (Ideal.span {(X : PowerSeries k)})
    (by
      rw [Ne, Ideal.span_singleton_eq_top]
      intro hu; have := isUnit_constantCoeff _ hu; simp at this)
  have : Φ f ∈ (⨅ i : ℕ, (Ideal.span {(X : PowerSeries k)}) ^ i • ⊤ : Submodule (PowerSeries k) E) :=
    Submodule.mem_iInf _ |>.mpr hmem
  rw [hbot, Submodule.mem_bot, hΦa, sub_eq_zero] at this
  exact this

end OMA.S_mo_447326.Sol6

open OMA.S_mo_447326.Sol6 in
theorem OMA.solution : type_of% @OMA.S_mo_447326.main := by
  intro k _ E _ _ _ _ _ D
  have h1 := key k E D
  refine ⟨h1, LinearMap.toSpanSingleton _ _ (D PowerSeries.X), ?_, ?_⟩
  · intro f; rw [h1 f]; rfl
  · intro h hh
    apply LinearMap.ext_ring
    have := hh PowerSeries.X
    rw [PowerSeries.derivative_X] at this
    rw [← this]
    simp
