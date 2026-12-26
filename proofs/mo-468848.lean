import OMAStatements.S_mo_468848
import Mathlib

namespace OMA_H_S
open MvPolynomial OMA.S_mo_468848

noncomputable def φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ := aeval ![0, s, u]

lemma φx : φ x = 0 := by simp [φ, x]
lemma φs : φ s = s := by simp [φ, s]
lemma φu : φ u = u := by simp [φ, u]

lemma mem (f p : MvPolynomial (Fin 3) ℂ) (hf : φ f = f) :
    p ∈ Ideal.span {x, f} ↔ f ∣ φ p := by
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 h
    rw [map_add, map_mul, map_mul, φx, hf, mul_zero, zero_add]
    exact dvd_mul_left _ _
  · rintro ⟨c, hc⟩
    have key : (Ideal.Quotient.mk (Ideal.span {x, f})).comp φ.toRingHom
        = Ideal.Quotient.mk (Ideal.span {x, f}) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [φ]
      · intro i
        fin_cases i
        · change Ideal.Quotient.mk _ (φ x) = Ideal.Quotient.mk _ x
          rw [φx, eq_comm, map_zero, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (by simp)
        · change Ideal.Quotient.mk _ (φ s) = Ideal.Quotient.mk _ s
          rw [φs]
        · change Ideal.Quotient.mk _ (φ u) = Ideal.Quotient.mk _ u
          rw [φu]
    have h1 := RingHom.congr_fun key p
    change Ideal.Quotient.mk _ (φ p) = Ideal.Quotient.mk _ p at h1
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← h1, Ideal.Quotient.eq_zero_iff_mem, hc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

lemma ps : Prime s := MvPolynomial.X_prime
lemma pu : Prime u := MvPolynomial.X_prime
lemma nsu : ¬ s ∣ u := by
  unfold s u
  rw [MvPolynomial.X_dvd_X]
  decide

lemma comb (n : ℕ) (q : MvPolynomial (Fin 3) ℂ) (h1 : s ^ n ∣ q) (h2 : u ∣ q) : s ^ n * u ∣ q := by
  obtain ⟨c, rfl⟩ := h2
  have := ps.pow_dvd_of_dvd_mul_left n nsu h1
  rw [mul_comm u c]
  exact mul_dvd_mul_right this u

end OMA_H_S

open OMA_H_S OMA.S_mo_468848 in
theorem OMA.solution : type_of% @OMA.S_mo_468848.main := by
  intro I I₁ I₂
  have hs2 : φ (s^2) = s^2 := by rw [map_pow, φs]
  have hs2u : φ (s^2*u) = s^2*u := by rw [map_mul, map_pow, φs, φu]
  have hsu : φ (s*u) = s*u := by rw [map_mul, φs, φu]
  have r1 : I₁.radical = Ideal.span {x, s} := by
    ext p
    rw [mem s p φs]
    constructor
    · rintro ⟨n, hn⟩
      rw [mem _ _ hs2, map_pow] at hn
      exact ps.dvd_of_dvd_pow ((dvd_pow_self s two_ne_zero).trans hn)
    · intro h
      refine ⟨2, ?_⟩
      rw [mem _ _ hs2, map_pow]
      exact pow_dvd_pow_of_dvd h 2
  have r2 : I₂.radical = Ideal.span {x, u} := by
    ext p
    rw [mem u p φu]
    constructor
    · rintro ⟨n, hn⟩
      rw [mem _ _ φu, map_pow] at hn
      exact pu.dvd_of_dvd_pow hn
    · intro h
      refine ⟨1, ?_⟩
      rw [pow_one, mem _ _ φu]
      exact h
  refine ⟨?_, r1, r2, ?_, ?_, ?_, ?_⟩
  · ext p
    rw [Ideal.mem_inf, mem _ _ hs2u, mem _ _ hs2, mem _ _ φu]
    constructor
    · intro h
      exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
    · rintro ⟨h1, h2⟩
      exact comb 2 _ h1 h2
  · ext p
    rw [mem _ p hsu]
    constructor
    · rintro ⟨n, hn⟩
      rw [mem _ _ hs2u, map_pow] at hn
      have h1 : s ∣ φ p := ps.dvd_of_dvd_pow
        (((dvd_pow_self s two_ne_zero).trans (dvd_mul_right _ _)).trans hn)
      have h2 : u ∣ φ p := pu.dvd_of_dvd_pow ((dvd_mul_left _ _).trans hn)
      have := comb 1 (φ p) (by rwa [pow_one]) h2
      rwa [pow_one] at this
    · intro h
      refine ⟨2, ?_⟩
      rw [mem _ _ hs2u, map_pow]
      refine dvd_trans ?_ (pow_dvd_pow_of_dvd h 2)
      exact ⟨u, by ring⟩
  · have hJ : (Ideal.span {x, s, u} : Ideal (MvPolynomial (Fin 3) ℂ)).radical = Ideal.span {x, s, u} := by
      refine le_antisymm ?_ Ideal.le_radical
      rintro p ⟨n, hn⟩
      have hle : Ideal.span {x, s, u} ≤ RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 3) ℂ →+* ℂ) := by
        rw [Ideal.span_le]
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl <;> simp [x, s, u]
      have h0 := hle hn
      rw [RingHom.mem_ker, map_pow] at h0
      have h00 := pow_eq_zero_iff'.1 h0
      have key : (Ideal.Quotient.mk (Ideal.span {x, s, u})).comp
          (MvPolynomial.C.comp MvPolynomial.constantCoeff)
          = Ideal.Quotient.mk (Ideal.span {x, s, u}) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp
        · intro i
          rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.constantCoeff_X, map_zero, map_zero,
            eq_comm, Ideal.Quotient.eq_zero_iff_mem]
          apply Ideal.subset_span
          fin_cases i <;> simp [x, s, u]
      have h1 := RingHom.congr_fun key p
      rw [RingHom.comp_apply, RingHom.comp_apply, h00.1, map_zero, map_zero, eq_comm,
        Ideal.Quotient.eq_zero_iff_mem] at h1
      exact h1
    rw [Ideal.radical_sup, r1, r2]
    have : Ideal.span {x, s} ⊔ Ideal.span {x, u} = (Ideal.span {x, s, u} : Ideal (MvPolynomial (Fin 3) ℂ)) := by
      rw [← Ideal.span_union]
      congr 1
      ext y
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [this, hJ]
  · intro h
    rw [mem _ _ hs2, φs] at h
    have h' : s ^ 2 ∣ s ^ 1 := by rwa [pow_one]
    have := (pow_dvd_pow_iff ps.ne_zero ps.not_unit).1 h'
    omega
  · rw [r1]
    exact Ideal.subset_span (by simp)
