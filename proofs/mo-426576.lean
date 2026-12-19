import OMAStatements.S_mo_426576
import Mathlib

namespace OMA.W3007

open Polynomial

universe u

def kk : Type u := ULift.{u} (ZMod 2)

instance : Field kk.{u} := inferInstanceAs (Field (ULift.{u} (ZMod 2)))

instance : Finite kk.{u} := inferInstanceAs (Finite (ULift.{u} (ZMod 2)))

abbrev KK : Type u := RatFunc kk.{u}

theorem perfect_kk : PerfectField kk.{u} := inferInstance

theorem alg_const (x : KK.{u}) (hx : IsAlgebraic kk.{u} x) :
    x ∈ Set.range (algebraMap kk.{u} KK.{u}) := by
  by_contra hc
  have hne : ¬ ∃ c, x = RatFunc.C c := by
    rintro ⟨c, rfl⟩
    exact hc ⟨c, by rw [RatFunc.algebraMap_eq_C]⟩
  exact RatFunc.transcendental_of_ne_C x hne hx

theorem curve_KK : OMA.S_mo_426576.IsCurveField kk.{u} KK.{u} := by
  refine ⟨⟨RatFunc.X, RatFunc.transcendental_X, ?_⟩, alg_const⟩
  rw [RatFunc.adjoin_X, IntermediateField.finrank_top]
  norm_num

theorem transc_Xinv : Transcendental kk.{u} (RatFunc.X : KK.{u})⁻¹ := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c, hc⟩
  have : (RatFunc.X : KK.{u}) = RatFunc.C c⁻¹ := by
    rw [map_inv₀, ← hc, inv_inv]
  apply RatFunc.transcendental_X (K := kk.{u})
  rw [this, ← RatFunc.algebraMap_eq_C]
  exact isAlgebraic_algebraMap _

noncomputable def polyEquiv (x : KK.{u}) (hx : Transcendental kk.{u} x) :
    kk.{u}[X] ≃ₐ[kk.{u}] Algebra.adjoin kk.{u} {x} :=
  (AlgEquiv.ofInjective (aeval x) (transcendental_iff_injective.1 hx)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval kk.{u} x).symm)

theorem chart_of (x : KK.{u}) (hx : Transcendental kk.{u} x)
    (hadj : IntermediateField.adjoin kk.{u} {x} = ⊤) :
    OMA.S_mo_426576.IsChart (Algebra.adjoin kk.{u} {x}) := by
  refine ⟨Algebra.FiniteType.equiv inferInstance (polyEquiv x hx), ?_, ?_⟩
  · exact IsIntegrallyClosed.of_equiv (polyEquiv x hx).toRingEquiv
  · rw [eq_top_iff, ← hadj]
    apply IntermediateField.adjoin_le_iff.2
    rintro _ rfl
    exact IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin rfl)

theorem adj_Xinv : IntermediateField.adjoin kk.{u} {(RatFunc.X : KK.{u})⁻¹} = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X]
  apply IntermediateField.adjoin_le_iff.2
  rintro _ rfl
  have : (RatFunc.X : KK.{u})⁻¹ ∈ IntermediateField.adjoin kk.{u} {(RatFunc.X : KK.{u})⁻¹} :=
    IntermediateField.subset_adjoin _ _ rfl
  have := IntermediateField.inv_mem _ this
  rwa [inv_inv] at this

noncomputable abbrev AA : Subalgebra kk.{u} KK.{u} := Algebra.adjoin kk.{u} {RatFunc.X}

noncomputable abbrev BB : Subalgebra kk.{u} KK.{u} :=
  Algebra.adjoin kk.{u} {(RatFunc.X : KK.{u})⁻¹}

theorem mono_mem (n m : ℕ) :
    (RatFunc.X : KK.{u}) ^ n * (RatFunc.X : KK.{u})⁻¹ ^ m ∈
      Subalgebra.toSubmodule AA.{u} ⊔ Subalgebra.toSubmodule BB.{u} := by
  have hX : (RatFunc.X : KK.{u}) ≠ 0 := RatFunc.X_ne_zero
  have hXA : (RatFunc.X : KK.{u}) ∈ AA.{u} := Algebra.subset_adjoin rfl
  have hXB : (RatFunc.X : KK.{u})⁻¹ ∈ BB.{u} := Algebra.subset_adjoin rfl
  rcases le_total m n with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : (RatFunc.X : KK.{u}) ^ (m + d) * (RatFunc.X : KK.{u})⁻¹ ^ m =
        (RatFunc.X : KK.{u}) ^ d := by
      rw [pow_add, mul_comm ((RatFunc.X : KK.{u}) ^ m), mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hX, one_pow, mul_one]
    rw [this]
    exact Submodule.mem_sup_left (Subalgebra.pow_mem _ hXA d)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : (RatFunc.X : KK.{u}) ^ n * (RatFunc.X : KK.{u})⁻¹ ^ (n + d) =
        (RatFunc.X : KK.{u})⁻¹ ^ d := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hX, one_pow, one_mul]
    rw [this]
    exact Submodule.mem_sup_right (Subalgebra.pow_mem _ hXB d)

theorem prod_mem (a b : KK.{u}) (ha : a ∈ AA.{u}) (hb : b ∈ BB.{u}) :
    a * b ∈ Subalgebra.toSubmodule AA.{u} ⊔ Subalgebra.toSubmodule BB.{u} := by
  rw [AA, Algebra.adjoin_singleton_eq_range_aeval] at ha
  rw [BB, Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => rw [map_add, add_mul]; exact Submodule.add_mem _ h1 h2
  | monomial n c =>
    induction q using Polynomial.induction_on' with
    | add q1 q2 h1 h2 => rw [map_add, mul_add]; exact Submodule.add_mem _ h1 h2
    | monomial m d =>
      change (aeval (RatFunc.X : KK.{u})) (monomial n c) *
        (aeval (RatFunc.X : KK.{u})⁻¹) (monomial m d) ∈ _
      simp only [aeval_monomial]
      have : (algebraMap kk.{u} KK.{u}) c * RatFunc.X ^ n *
          ((algebraMap kk.{u} KK.{u}) d * (RatFunc.X : KK.{u})⁻¹ ^ m) =
          (c * d) • ((RatFunc.X : KK.{u}) ^ n * (RatFunc.X : KK.{u})⁻¹ ^ m) := by
        rw [Algebra.smul_def, map_mul]; ring
      rw [this]
      exact Submodule.smul_mem _ _ (mono_mem n m)

theorem cover_AB : OMA.S_mo_426576.IsCover AA.{u} BB.{u} := by
  refine ⟨chart_of _ RatFunc.transcendental_X RatFunc.adjoin_X,
    chart_of _ transc_Xinv adj_Xinv, ?_⟩
  intro V hV
  rcases hV RatFunc.X with h | h
  · left
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 h)
  · right
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 h)

theorem coverGenus_AB : OMA.S_mo_426576.coverGenus AA.{u} BB.{u} = 0 := by
  unfold OMA.S_mo_426576.coverGenus
  have htop : (Subalgebra.toSubmodule AA.{u} ⊔ Subalgebra.toSubmodule BB.{u}).comap
      (OMA.S_mo_426576.overlap AA.{u} BB.{u}).subtype = ⊤ := by
    rw [Submodule.comap_subtype_eq_top]
    unfold OMA.S_mo_426576.overlap
    rw [Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    exact prod_mem (a : KK.{u}) (b : KK.{u}) a.2 b.2
  have : Subsingleton (OMA.S_mo_426576.overlap AA.{u} BB.{u} ⧸
      (Subalgebra.toSubmodule AA.{u} ⊔ Subalgebra.toSubmodule BB.{u}).comap
      (OMA.S_mo_426576.overlap AA.{u} BB.{u}).subtype) :=
    Submodule.Quotient.subsingleton_iff.2 htop
  exact Module.finrank_zero_of_subsingleton

theorem genus_KK : OMA.S_mo_426576.genus kk.{u} KK.{u} = 0 := by
  unfold OMA.S_mo_426576.genus
  apply Nat.sInf_eq_zero.2
  left
  exact ⟨AA, BB, cover_AB, coverGenus_AB⟩

theorem fieldRange_id : (AlgHom.id kk.{u} KK.{u}).fieldRange = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact ⟨x, rfl⟩

theorem degree_id : OMA.S_mo_426576.degree (AlgHom.id kk.{u} KK.{u}) = 1 := by
  unfold OMA.S_mo_426576.degree
  rw [fieldRange_id, IntermediateField.finrank_top]

theorem aux : ¬ (∀ (k K L M N : Type u) [Field k] [PerfectField k]
      [Field K] [Field L] [Field M] [Field N]
      [Algebra k K] [Algebra k L] [Algebra k M] [Algebra k N],
    OMA.S_mo_426576.IsCurveField k K → OMA.S_mo_426576.IsCurveField k L →
    OMA.S_mo_426576.IsCurveField k M → OMA.S_mo_426576.IsCurveField k N →
    ∀ (f : L →ₐ[k] K) (g : M →ₐ[k] K) (h : N →ₐ[k] K),
    0 < OMA.S_mo_426576.degree f → 0 < OMA.S_mo_426576.degree g →
    0 < OMA.S_mo_426576.degree h →
    f.fieldRange ⊔ g.fieldRange = ⊤ →
    f.fieldRange ⊔ h.fieldRange = ⊤ →
    g.fieldRange ⊔ h.fieldRange = ⊤ →
    ∃ B : ℕ, OMA.S_mo_426576.genus k K ≤ B ∧
      B < OMA.S_mo_426576.pairBound (OMA.S_mo_426576.degree f) (OMA.S_mo_426576.degree g)
        (OMA.S_mo_426576.genus k L) (OMA.S_mo_426576.genus k M) ∧
      B < OMA.S_mo_426576.pairBound (OMA.S_mo_426576.degree f) (OMA.S_mo_426576.degree h)
        (OMA.S_mo_426576.genus k L) (OMA.S_mo_426576.genus k N) ∧
      B < OMA.S_mo_426576.pairBound (OMA.S_mo_426576.degree g) (OMA.S_mo_426576.degree h)
        (OMA.S_mo_426576.genus k M) (OMA.S_mo_426576.genus k N)) := by
  intro H
  have hdeg : 0 < OMA.S_mo_426576.degree (AlgHom.id kk.{u} KK.{u}) := by rw [degree_id]; norm_num
  have hsup : (AlgHom.id kk.{u} KK.{u}).fieldRange ⊔ (AlgHom.id kk.{u} KK.{u}).fieldRange = ⊤ := by
    rw [fieldRange_id, top_sup_eq]
  obtain ⟨B, _, hB, _, _⟩ := H kk.{u} KK.{u} KK.{u} KK.{u} KK.{u} curve_KK curve_KK curve_KK curve_KK
    (AlgHom.id _ _) (AlgHom.id _ _) (AlgHom.id _ _) hdeg hdeg hdeg hsup hsup hsup
  rw [degree_id, genus_KK] at hB
  simp [OMA.S_mo_426576.pairBound] at hB

end OMA.W3007

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426576.main) := OMA.W3007.aux
