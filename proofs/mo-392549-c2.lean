import OMAStatements.S_mo_392549_c2
import Mathlib

namespace W4P392549

open Polynomial

/-- Hensel: if `‖1 - d‖ < ‖2‖²` in `ℤ_[p]`, then `d` is a square in `ℚ_[p]`. -/
lemma sq_of_hensel {p : ℕ} [Fact p.Prime] (d : ℤ)
    (h : ‖((1 - d : ℤ) : ℤ_[p])‖ < ‖(2 : ℤ_[p])‖ ^ 2) : IsSquare ((d : ℚ_[p])) := by
  have hF : ‖(X ^ 2 - C d : ℤ[X]).aeval (1 : ℤ_[p])‖ <
      ‖(derivative (X ^ 2 - C d : ℤ[X])).aeval (1 : ℤ_[p])‖ ^ 2 := by
    simpa [derivative_X_pow, map_ofNat] using h
  obtain ⟨z, hz, -⟩ := hensels_lemma hF
  have hz' : z ^ 2 = (d : ℤ_[p]) := by
    simp at hz; linear_combination hz
  refine ⟨(z : ℚ_[p]), ?_⟩
  have := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hz'
  simp only [PadicInt.coe_pow, PadicInt.coe_intCast] at this
  rw [← this]; ring

lemma not_sq_mod3 (d : ℕ) (h : d % 3 = 2) : ¬ IsSquare (d : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨r, rfl⟩
  have := Nat.mod_lt r (show 3 > 0 by norm_num)
  rw [Nat.mul_mod] at h
  interval_cases (r % 3) <;> simp_all

lemma not_sq_mod4 (d : ℕ) (h : d % 4 = 3) : ¬ IsSquare (d : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨r, rfl⟩
  have := Nat.mod_lt r (show 4 > 0 by norm_num)
  rw [Nat.mul_mod] at h
  interval_cases (r % 4) <;> simp_all

/-- For odd `p`, `‖2‖ = 1`, so `p ∣ d - 1` suffices. -/
lemma sq_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (d : ℕ) (hd : (p : ℤ) ∣ 1 - (d : ℤ)) :
    IsSquare ((d : ℕ) : ℚ_[p]) := by
  have h2 : ‖(2 : ℤ_[p])‖ = 1 := by
    have := (PadicInt.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr
      ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2)
    simpa using this
  have h1 : ‖((1 - (d : ℤ) : ℤ) : ℤ_[p])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).mpr hd
  have := sq_of_hensel (p := p) (d : ℤ) (by rw [h2]; simpa using h1)
  simpa using this

/-- For each `p` some positive non-square integer is a square in `ℚ_[p]`. -/
lemma exists_sq (p : ℕ) [hp : Fact p.Prime] :
    ∃ d : ℕ, 0 < d ∧ ¬ IsSquare (d : ℚ) ∧ IsSquare (d : ℚ_[p]) := by
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨17, by norm_num, not_sq_mod3 17 (by norm_num), ?_⟩
    have h2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
      have := PadicInt.norm_p (p := 2)
      simpa using this
    have h16 : ‖((1 - 17 : ℤ) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(4 : ℕ) : ℤ) :=
      PadicInt.norm_int_le_pow_iff_dvd.mpr (by norm_num)
    have := sq_of_hensel (p := 2) 17 (by
      rw [h2]
      refine lt_of_le_of_lt h16 ?_
      norm_num)
    simpa using this
  by_cases hp3 : p = 3
  · subst hp3
    refine ⟨7, by norm_num, not_sq_mod4 7 (by norm_num), ?_⟩
    exact sq_odd (by norm_num) 7 (by norm_num)
  · have hp5 : p % 3 = 1 ∨ p % 3 = 2 := by
      have h := hp.out.eq_one_or_self_of_dvd 3
      have : p % 3 ≠ 0 := by
        intro h0
        rcases h (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
      omega
    rcases hp5 with h | h
    · refine ⟨1 + p, by omega, not_sq_mod3 _ (by omega), ?_⟩
      exact sq_odd hp2 _ ⟨-1, by push_cast; ring⟩
    · refine ⟨1 + 2 * p, by omega, not_sq_mod3 _ (by omega), ?_⟩
      exact sq_odd hp2 _ ⟨-2, by push_cast; ring⟩

/-- The quadratic field `ℚ(√d)` embeds wherever `d` is a square. -/
lemma exists_quadratic (p : ℕ) [hp : Fact p.Prime] : ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
    Module.finrank ℚ K = 2 ∧ IsGalois ℚ K ∧ Nonempty (K →ₐ[ℚ] ℚ_[p]) ∧ Nonempty (K →ₐ[ℚ] ℝ) := by
  obtain ⟨d, -, hns, z, hz⟩ := exists_sq p
  have hirr : Irreducible (X ^ 2 - C (d : ℚ)) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => hns ⟨b, by rw [← hb]; ring⟩
  have : Fact (Irreducible (X ^ 2 - C (d : ℚ))) := ⟨hirr⟩
  have hne : (X ^ 2 - C (d : ℚ)) ≠ 0 := hirr.ne_zero
  have hfr : Module.finrank ℚ (AdjoinRoot (X ^ 2 - C (d : ℚ))) = 2 := by
    rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have : Algebra.IsQuadraticExtension ℚ (AdjoinRoot (X ^ 2 - C (d : ℚ))) := ⟨hfr⟩
  have : FiniteDimensional ℚ (AdjoinRoot (X ^ 2 - C (d : ℚ))) :=
    Module.finite_of_finrank_pos (by omega)
  refine ⟨AdjoinRoot (X ^ 2 - C (d : ℚ)), inferInstance, inferInstance, hfr, ⟨⟩,
    ⟨AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ _) z ?_⟩, ⟨AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ _) (√(d : ℝ)) ?_⟩⟩
  · simp [hz, pow_two]
  · simp

open AlgebraicGeometry CategoryTheory OMA.S_mo_392549_c2

/-- Points push forward along field embeddings over `ℚ`. -/
lemma HasPoint.map {V : Scheme.{0}} {w : V ⟶ Spec (.of ℚ)} {K F : Type} [Field K] [Algebra ℚ K]
    [Field F] [Algebra ℚ F] (h : HasPoint w K) (i : K →ₐ[ℚ] F) : HasPoint w F := by
  obtain ⟨f, hf⟩ := h
  refine ⟨Spec.map (CommRingCat.ofHom i.toRingHom) ≫ f, ?_⟩
  rw [Category.assoc, hf, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact i.comp_algebraMap

end W4P392549

open W4P392549 OMA.S_mo_392549_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_392549_c2.main := by
  refine ⟨fun V w h => ?_, fun p _ => exists_quadratic p⟩
  have key : ∀ (p : ℕ) [Fact p.Prime], HasPoint w ℚ_[p] ∧ HasPoint w ℝ := by
    intro p _
    obtain ⟨K, _, _, hfr, hG, ⟨i⟩, ⟨j⟩⟩ := exists_quadratic p
    have : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
    have hK : HasPoint w K := h K fun hb => by
      have := (LinearEquiv.ofBijective (Algebra.linearMap ℚ K) hb).finrank_eq
      rw [Module.finrank_self, hfr] at this
      omega
    exact ⟨W4P392549.HasPoint.map hK i, W4P392549.HasPoint.map hK j⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨fun p _ => (key p).1, (key 2).2⟩
