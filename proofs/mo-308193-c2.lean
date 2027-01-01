import OMAStatements.S_mo_308193_c2
import Mathlib

namespace P308193
open OMA.S_mo_308193_c2 Module

lemma deg (K : Type) [Field K] [NumberField K]
    (h2 : 2 ≤ |NumberField.discr K|) (h5 : |NumberField.discr K| ≤ 5) : finrank ℚ K = 2 := by
  have hpos : 0 < finrank ℚ K := finrank_pos
  by_contra hne
  rcases Nat.lt_or_ge 1 (finrank ℚ K) with h1 | h1
  · have h3 : 3 ≤ finrank ℚ K := by omega
    have hb := NumberField.abs_discr_ge h1
    have h5' : ((|NumberField.discr K| : ℤ) : ℝ) ≤ 5 := by exact_mod_cast h5
    have hp := Real.pi_gt_three
    have : (3 * Real.pi / 4) ^ 3 ≤ (3 * Real.pi / 4) ^ finrank ℚ K :=
      pow_le_pow_right₀ (by linarith) h3
    have h4 : (9/4 : ℝ) ^ 3 ≤ (3 * Real.pi / 4) ^ 3 := by gcongr; linarith
    norm_num at h4 h5' hb
    linarith
  · have h1 : finrank ℚ K = 1 := by omega
    have e : ℚ ≃ₐ[ℚ] K := by
      have hb : (⊥ : Subalgebra ℚ K) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h1
      exact (Algebra.botEquiv ℚ K).symm.trans ((Subalgebra.equivOfEq _ _ hb).trans Subalgebra.topEquiv)
    have := NumberField.discr_eq_discr_of_algEquiv ℚ e
    rw [← this, NumberField.discr_rat] at h2
    norm_num at h2

lemma clos (K : Type) [Field K] [NumberField K] [Normal ℚ K] :
    Nonempty (GaloisGroupOfClosure K ≃* (K ≃ₐ[ℚ] K)) := by
  let f : K →ₐ[ℚ] AlgebraicClosure K := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  let e : K ≃ₐ[ℚ] f.fieldRange := AlgEquiv.ofInjectiveField f
  have hn : Normal ℚ f.fieldRange := Normal.of_algEquiv e
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  have : IsAlgClosure ℚ (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
  have : Normal ℚ (AlgebraicClosure K) := IsAlgClosure.normal ℚ _
  have h : IntermediateField.normalClosure ℚ K (AlgebraicClosure K) = f.fieldRange := by
    apply le_antisymm
    · rw [normalClosure_le_iff]
      intro g
      have := IntermediateField.normal_iff_forall_fieldRange_eq.1 hn (g.comp e.symm.toAlgHom)
      rw [← this]
      rintro _ ⟨x, rfl⟩
      exact ⟨e x, congrArg g (e.symm_apply_apply x)⟩
    · exact AlgHom.fieldRange_le_normalClosure f
  exact ⟨AlgEquiv.autCongr ((IntermediateField.equivOfEq h).trans e.symm)⟩

lemma grp (K : Type) [Field K] [NumberField K] (h : finrank ℚ K = 2) :
    Nonempty (GaloisGroupOfClosure K ≃* Multiplicative (ZMod 2)) := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨h⟩
  have : IsGalois ℚ K := inferInstance
  obtain ⟨e⟩ := clos K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨e.trans (mulEquivOfPrimeCardEq (p := 2) (by rw [IsGalois.card_aut_eq_finrank, h]) (by simp))⟩

lemma ident (d : ℤ) (h2 : 2 ≤ |d|) (h5 : |d| ≤ 5)
    (hex : ∃ (K : Type) (_ : Field K) (_ : NumberField K), NumberField.discr K = d) :
    IdentifiesGaloisGroup d := by
  refine ⟨hex, ?_⟩
  intro K L _ _ _ _ hK hL
  subst hK
  obtain ⟨a⟩ := grp K (deg K h2 h5)
  obtain ⟨b⟩ := grp L (deg L (by rw [hL]; exact h2) (by rw [hL]; exact h5))
  exact ⟨a.trans b.symm⟩

end P308193

theorem OMA.solution : type_of% @OMA.S_mo_308193_c2.main := by
  refine ⟨fun K _ _ h2 h5 => ⟨P308193.deg K h2 h5, P308193.grp K (P308193.deg K h2 h5)⟩, ?_, ?_⟩
  · refine P308193.ident _ (by norm_num) (by norm_num) ⟨CyclotomicField 3 ℚ, inferInstance, inferInstance, ?_⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := CyclotomicField.isCyclotomicExtension 3 ℚ
    have := IsCyclotomicExtension.Rat.discr_prime 3 (CyclotomicField 3 ℚ)
    rw [this]; norm_num
  · refine P308193.ident _ (by norm_num) (by norm_num) ⟨CyclotomicField 4 ℚ, inferInstance, inferInstance, ?_⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    have := IsCyclotomicExtension.Rat.discr_prime_pow_succ 2 1 (CyclotomicField 4 ℚ)
    rw [this]; norm_num
