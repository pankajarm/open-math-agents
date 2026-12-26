import OMAStatements.S_grothendieck_s_birational_section_conjecture_over_finitely_g_p_0002
import Mathlib

namespace OMA_H_O
open IsLocalRing

lemma range_of_alg {K A E M : Type} [Field K] [Field A] [Field E] [Field M]
    [Algebra K A] [Algebra K E] [IsAlgClosed E] [Algebra.IsAlgebraic K A]
    (φ : E →+* M) (ψ : A →+* M)
    (h : ψ.comp (algebraMap K A) = φ.comp (algebraMap K E)) (x : A) :
    ∃ e, φ e = ψ x := by
  letI : Algebra E M := φ.toAlgebra
  have hx : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hi : IsIntegral E (ψ x) := by
    refine ⟨(minpoly K x).map (algebraMap K E), (minpoly.monic hx).map _, ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ (φ.comp (algebraMap K E)) (ψ x) (minpoly K x) = 0
    rw [← h, ← Polynomial.hom_eval₂]
    have := minpoly.aeval K x
    rw [Polynomial.aeval_def] at this
    rw [this, map_zero]
  exact minpoly.mem_range_of_degree_eq_one E (ψ x)
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hi))

lemma exists_algHom {K A E M : Type} [Field K] [Field A] [Field E] [Field M]
    [Algebra K A] [Algebra K E] [IsAlgClosed E] [Algebra.IsAlgebraic K A]
    (φ : E →+* M) (ψ : A →+* M)
    (h : ψ.comp (algebraMap K A) = φ.comp (algebraMap K E))
    (F : IntermediateField K E) (hF : ∀ x e, φ e = ψ x → e ∈ F) :
    Nonempty (A →ₐ[K] F) := by
  choose f hf using range_of_alg φ ψ h
  have inj := φ.injective
  refine ⟨{ toFun := fun x => ⟨f x, hF x _ (hf x)⟩, map_one' := ?_, map_mul' := ?_,
            map_zero' := ?_, map_add' := ?_, commutes' := ?_ }⟩
  · apply Subtype.ext; apply inj; simp [hf]
  · intro x y; apply Subtype.ext; apply inj; simp [hf]
  · apply Subtype.ext; apply inj; simp [hf]
  · intro x y; apply Subtype.ext; apply inj; simp [hf]
  · intro r; apply Subtype.ext; apply inj
    change φ (f _) = φ (algebraMap K E r)
    rw [hf]; exact RingHom.congr_fun h r

lemma fixed_fin {K E : Type} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    (Γ : OpenSubgroup (E ≃ₐ[K] E)) :
    FiniteDimensional K (IntermediateField.fixedField Γ.toSubgroup) ∧
    Module.finrank K (IntermediateField.fixedField Γ.toSubgroup) = Γ.toSubgroup.index := by
  have h : (IntermediateField.fixedField Γ.toSubgroup).fixingSubgroup = Γ.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨Γ.toSubgroup, Γ.isClosed⟩
  constructor
  · rw [← InfiniteGalois.isOpen_iff_finite, h]; exact Γ.isOpen
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, h]

lemma dvd_of_hom {K A B : Type} [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) : Module.finrank K A ∣ Module.finrank K B := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  haveI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  exact ⟨_, (Module.finrank_mul_finrank K A B).symm⟩

lemma conj_sub {G : Type} [Group G] (D : Subgroup G) (J : Subgroup D) [J.Normal] :
    D ≤ Subgroup.normalizer (J.map D.subtype : Subgroup G) := by
  have key : ∀ g ∈ D, ∀ h ∈ J.map D.subtype, g * h * g⁻¹ ∈ J.map D.subtype := by
    rintro g hg _ ⟨h, hh, rfl⟩
    exact ⟨⟨g, hg⟩ * h * ⟨g, hg⟩⁻¹, Subgroup.Normal.conj_mem inferInstance h hh _, rfl⟩
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨key g hg h, fun hh => ?_⟩
  have := key g⁻¹ (inv_mem hg) _ hh
  simpa [mul_assoc] using this

lemma le_norm {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (W : ValuationSubring Ω) :
    W.decompositionSubgroup L ≤ Subgroup.normalizer
      ((W.inertiaSubgroup L).map (W.decompositionSubgroup L).subtype : Subgroup (Ω ≃ₐ[L] Ω)) := by
  haveI : (W.inertiaSubgroup L).Normal := MonoidHom.normal_ker _
  exact conj_sub _ _

lemma main_proof
    (K L E Ω : Type) [Field K] [CharZero K] [Field L] [Field E] [Field Ω]
      [Algebra K L] [Algebra K E] [IsAlgClosure K E]
      [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
      (i : E →ₐ[K] Ω) (Γ : OpenSubgroup (E ≃ₐ[K] E)) (s : Γ →* (Ω ≃ₐ[L] Ω))
      (V : ValuationSubring L) [Algebra K V] [IsScalarTower K V L]
      [Algebra.IsAlgebraic K (ResidueField V)] (W : ValuationSubring Ω)
      (hVW : W.comap (algebraMap L Ω) = V)
      (hs : ∀ (γ : Γ) (x : E), s γ (i x) = i (γ.val x))
      (hD : s.range ≤ W.decompositionSubgroup L) :
      let I := (W.inertiaSubgroup L).map (W.decompositionSubgroup L).subtype
      s.range ≤ Subgroup.normalizer I ∧ Disjoint s.range I ∧
      Nonempty (ResidueField V →ₐ[K] ↥(IntermediateField.fixedField Γ.toSubgroup)) ∧
      FiniteDimensional K (ResidueField V) ∧
      Module.finrank K (ResidueField V) ∣ Γ.toSubgroup.index ∧
      (Γ = ⊤ → Function.Bijective (algebraMap K (ResidueField V))) := by
  intro I
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  haveI : Algebra.IsAlgebraic K E := IsAlgClosure.isAlgebraic
  haveI : IsGalois K E := { }
  have hmem : ∀ x : L, x ∈ V ↔ algebraMap L Ω x ∈ W := by
    intro x; rw [← hVW]; rfl
  have hKV : ∀ a : K, ((algebraMap K V a : V) : L) = algebraMap K L a := fun a =>
    (IsScalarTower.algebraMap_apply K V L a).symm
  have hKW : ∀ a : K, algebraMap K Ω a ∈ W := by
    intro a
    rw [IsScalarTower.algebraMap_apply K L Ω, ← hmem, ← hKV]
    exact (algebraMap K V a).2
  have hiW : ∀ e : E, i e ∈ W := by
    intro e
    have he : IsIntegral K (i e) :=
      ((Algebra.IsAlgebraic.isAlgebraic (R := K) e).isIntegral).map i
    let j : K →+* W := (algebraMap K Ω).codRestrict W.toSubring hKW
    have : IsIntegral W (i e) := by
      obtain ⟨p, hp, h0⟩ := he
      refine ⟨p.map j, hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact h0
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    rw [← hy]; exact y.2
  let iW : E →+* W := i.toRingHom.codRestrict W.toSubring hiW
  let φ : E →+* ResidueField W := (residue W).comp iW
  let vW : V →+* W := ((algebraMap L Ω).comp V.subtype).codRestrict W.toSubring
    (fun x => (hmem _).1 x.2)
  haveI : IsLocalHom vW := by
    constructor
    intro a ha
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have hb' : algebraMap L Ω (a : L) * (b : Ω) = 1 := congrArg Subtype.val hb
    have ha0 : (a : L) ≠ 0 := by
      intro h; rw [h, map_zero, zero_mul] at hb'; exact zero_ne_one hb'
    have hinv : (a : L)⁻¹ ∈ V := by
      rw [hmem, map_inv₀, ← eq_inv_of_mul_eq_one_right hb']; exact b.2
    exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))
  let ψ : ResidueField V →+* ResidueField W := ResidueField.map vW
  have hcomp : ψ.comp (algebraMap K (ResidueField V)) = φ.comp (algebraMap K E) := by
    ext a
    change residue W (vW (algebraMap K V a)) = residue W (iW (algebraMap K E a))
    congr 1
    apply Subtype.ext
    change algebraMap L Ω ((algebraMap K V a : V) : L) = i (algebraMap K E a)
    rw [hKV, ← IsScalarTower.algebraMap_apply, i.commutes]
  have hact : ∀ (γ : Γ) (e : E),
      (⟨s γ, hD ⟨γ, rfl⟩⟩ : W.decompositionSubgroup L) • φ e = φ (γ.val e) := by
    intro γ e
    change _ • residue W (iW e) = residue W (iW _)
    rw [← ResidueField.residue_smul]
    congr 1
    exact Subtype.ext (hs γ e)
  have hactV : ∀ (g : W.decompositionSubgroup L) (x : ResidueField V), g • ψ x = ψ x := by
    intro g x
    obtain ⟨v, rfl⟩ := residue_surjective x
    change g • residue W (vW v) = residue W (vW v)
    rw [← ResidueField.residue_smul]
    congr 1
    exact Subtype.ext (g.1.commutes (v : L))
  have hhom : Nonempty (ResidueField V →ₐ[K]
      ↥(IntermediateField.fixedField Γ.toSubgroup)) := by
    apply exists_algHom φ ψ hcomp
    intro x e hxe
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    apply φ.injective
    have := hact ⟨g, hg⟩ e
    rw [hxe, hactV] at this
    rw [hxe]; exact this.symm
  obtain ⟨hfin, hidx⟩ := fixed_fin Γ
  obtain ⟨f⟩ := id hhom
  have hdim : FiniteDimensional K (ResidueField V) :=
    FiniteDimensional.of_injective f.toLinearMap f.toRingHom.injective
  have hdvd : Module.finrank K (ResidueField V) ∣ Γ.toSubgroup.index := by
    rw [← hidx]; exact dvd_of_hom f
  refine ⟨?_, ?_, hhom, hdim, hdvd, ?_⟩
  · exact hD.trans (le_norm W)
  · rw [Subgroup.disjoint_def]
    rintro _ ⟨γ, rfl⟩ ⟨h, hh, hhe⟩
    have h1 : h = ⟨s γ, hD ⟨γ, rfl⟩⟩ := Subtype.ext hhe
    have h2 : ∀ z : ResidueField W, h • z = z := by
      intro z
      have := MonoidHom.mem_ker.mp hh
      exact RingEquiv.congr_fun this z
    have h3 : γ = 1 := by
      apply Subtype.ext
      apply AlgEquiv.ext
      intro e
      apply φ.injective
      rw [← hact, ← h1, h2]; rfl
    rw [h3, map_one]
  · intro hT
    have h1 : Module.finrank K (ResidueField V) = 1 := by
      rw [hT] at hdvd
      have ht : ((⊤ : OpenSubgroup (E ≃ₐ[K] E)).toSubgroup).index = 1 := Subgroup.index_top
      rw [ht] at hdvd
      exact Nat.dvd_one.mp hdvd
    exact Module.Free.bijective_algebraMap_of_finrank_eq_one h1

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_grothendieck_s_birational_section_conjecture_over_finitely_g_p_0002.main := by
  intro K L E Ω _ _ _ _ _ _ _ _ _ _ _ _ i Γ s V _ _ _ W h1 h2 h3
  exact OMA_H_O.main_proof K L E Ω i Γ s V W h1 h2 h3
