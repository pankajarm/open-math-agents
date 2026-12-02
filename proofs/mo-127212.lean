import OMAStatements.S_mo_127212
import Mathlib

namespace OMA.W232

open MvPolynomial

theorem fiber_comp (P : Ideal (MvPolynomial (Fin 2) ℤ)) (p : ℕ)
    [CharP (MvPolynomial (Fin 2) ℤ ⧸ P) p] :
    (eval₂Hom (ZMod.castHom (dvd_refl p) (MvPolynomial (Fin 2) ℤ ⧸ P))
      (fun i => Ideal.Quotient.mk P (X i))).comp
      (MvPolynomial.map (Int.castRingHom (ZMod p))) = Ideal.Quotient.mk P := by
  apply MvPolynomial.ringHom_ext'
  · exact RingHom.ext_int _ _
  · intro i
    simp

theorem fiber_ker (P : Ideal (MvPolynomial (Fin 2) ℤ)) (p : ℕ)
    [CharP (MvPolynomial (Fin 2) ℤ ⧸ P) p] :
    (RingHom.ker (eval₂Hom (ZMod.castHom (dvd_refl p) (MvPolynomial (Fin 2) ℤ ⧸ P))
      (fun i => Ideal.Quotient.mk P (X i)))).comap
      (MvPolynomial.map (Int.castRingHom (ZMod p))) = P := by
  rw [RingHom.comap_ker, fiber_comp, Ideal.mk_ker]

theorem fiber_surj (P : Ideal (MvPolynomial (Fin 2) ℤ)) (p : ℕ)
    [CharP (MvPolynomial (Fin 2) ℤ ⧸ P) p] :
    Function.Surjective (eval₂Hom (ZMod.castHom (dvd_refl p) (MvPolynomial (Fin 2) ℤ ⧸ P))
      (fun i => Ideal.Quotient.mk P (X i))) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨MvPolynomial.map (Int.castRingHom (ZMod p)) x, ?_⟩
  rw [← RingHom.comp_apply, fiber_comp]

theorem generic_ker (P : Ideal (MvPolynomial (Fin 2) ℤ)) [P.IsPrime]
    [CharZero (MvPolynomial (Fin 2) ℤ ⧸ P)] :
    ∃ J : Ideal (MvPolynomial (Fin 2) ℚ), J.IsPrime ∧
      J.comap (MvPolynomial.map (algebraMap ℤ ℚ)) = P := by
  set R := MvPolynomial (Fin 2) ℤ ⧸ P
  set K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have : CharZero K := charZero_of_injective_algebraMap hinj
  let φ : MvPolynomial (Fin 2) ℚ →+* K :=
    eval₂Hom (algebraMap ℚ K) (fun i => algebraMap R K (Ideal.Quotient.mk P (X i)))
  have hcomp : φ.comp (MvPolynomial.map (algebraMap ℤ ℚ)) =
      (algebraMap R K).comp (Ideal.Quotient.mk P) := by
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · intro i
      simp [φ]
  refine ⟨RingHom.ker φ, RingHom.ker_isPrime φ, ?_⟩
  rw [RingHom.comap_ker, hcomp]
  ext x
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  constructor
  · intro h
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact hinj (by rw [h, map_zero])
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]

theorem toFiber_surj (p : ℕ) :
    Function.Surjective (MvPolynomial.map (σ := Fin 2) (Int.castRingHom (ZMod p))) :=
  MvPolynomial.map_surjective _ (ZMod.intCast_surjective)

end OMA.W232

open OMA.W232 in
theorem OMA.solution : type_of% @OMA.S_mo_127212.main := by
  refine ⟨fun P => ⟨fun hP => ?_, fun h => ?_⟩, fun I _ P => ⟨fun ⟨hIP, hP⟩ => ?_, fun h => ?_⟩⟩
  · obtain ⟨p, hp⟩ := CharP.exists (MvPolynomial (Fin 2) ℤ ⧸ P)
    rcases CharP.char_is_prime_or_zero (MvPolynomial (Fin 2) ℤ ⧸ P) p with h | h
    · right
      exact ⟨p, h, _, RingHom.ker_isPrime _, fiber_ker P p⟩
    · left
      subst h
      have := (CharP.charP_zero_iff_charZero (MvPolynomial (Fin 2) ℤ ⧸ P)).mp hp
      exact generic_ker P
  · rcases h with ⟨J, hJ, rfl⟩ | ⟨p, _, J, hJ, rfl⟩
    · exact hJ.comap _
    · exact hJ.comap _
  · obtain ⟨p, hp⟩ := CharP.exists (MvPolynomial (Fin 2) ℤ ⧸ P)
    let : Field (MvPolynomial (Fin 2) ℤ ⧸ P) := Ideal.Quotient.field P
    rcases CharP.char_is_prime_or_zero (MvPolynomial (Fin 2) ℤ ⧸ P) p with h | h
    · refine ⟨p, h, _, RingHom.ker_isMaximal_of_surjective _ (fiber_surj P p), ?_, fiber_ker P p⟩
      rw [Ideal.map_le_iff_le_comap]
      exact hIP.trans (fiber_ker P p).ge
    · exfalso
      subst h
      have := (CharP.charP_zero_iff_charZero (MvPolynomial (Fin 2) ℤ ⧸ P)).mp hp
      let f : (MvPolynomial (Fin 2) ℤ ⧸ I) →ₗ[ℤ] (MvPolynomial (Fin 2) ℤ ⧸ P) :=
        (Ideal.Quotient.factor hIP).toAddMonoidHom.toIntLinearMap
      have hf : Function.Surjective f := Ideal.Quotient.factor_surjective hIP
      have : Module.Finite ℤ (MvPolynomial (Fin 2) ℤ ⧸ P) := Module.Finite.of_surjective f hf
      have hinj : Function.Injective (algebraMap ℤ (MvPolynomial (Fin 2) ℤ ⧸ P)) :=
        Int.cast_injective
      exact Int.not_isField ((Algebra.IsIntegral.isField_iff_isField hinj).mpr
        (Field.toIsField _))
  · obtain ⟨p, _, J, hJ, hIJ, rfl⟩ := h
    refine ⟨Ideal.map_le_iff_le_comap.mp hIJ, ?_⟩
    exact Ideal.comap_isMaximal_of_surjective _ (toFiber_surj p)
