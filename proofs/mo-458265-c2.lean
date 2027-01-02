import OMAStatements.S_mo_458265_c2

namespace OMA.S_mo_458265_c2_Proof

open CategoryTheory ProfiniteGrp Classical
open OMA.S_mo_458265_c2

private lemma conjunct1 :
    ∀ (G : ProfiniteGrp) (q : G ⟶ CompletedCyclic) (g : G), q g = generator →
      ∃ s : CompletedCyclic ⟶ G, s ≫ q = 𝟙 CompletedCyclic ∧ s generator = g := by
  intro G q g hg
  let f : InfiniteCyclic ⟶ GrpCat.of G := GrpCat.ofHom (zpowersHom G g)
  let s : CompletedCyclic ⟶ G := ProfiniteCompletion.lift f
  have hs : ∀ x : Multiplicative ℤ,
      s (ProfiniteCompletion.etaFn InfiniteCyclic x) = zpowersHom G g x := by
    intro x
    exact ConcreteCategory.congr_hom (ProfiniteCompletion.lift_eta f) x
  have hsg : s generator = g :=
    (hs (Multiplicative.ofAdd (1 : ℤ))).trans (by simp)
  refine ⟨s, ?_, hsg⟩
  apply ProfiniteCompletion.lift_unique
  ext
  change q (s generator) = generator
  rw [hsg, hg]

section LocalFieldTheory

variable {p : ℕ} [Fact p.Prime]

private lemma mem_ringOfIntegers_iff_norm_le_one
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : K) :
    x ∈ ringOfIntegers K ↔ ‖(x : PadicAlgCl p)‖ ≤ 1 := by
  change (PadicAlgCl.valued p).v (x : PadicAlgCl p) ≤ 1 ↔ ‖(x : PadicAlgCl p)‖ ≤ 1
  rw [PadicAlgCl.valuation_def]
  exact_mod_cast Iff.rfl

private lemma isLocalHom_inc {E F : IntermediateField ℚ_[p] (PadicAlgCl p)} (hEF : E ≤ F) :
    IsLocalHom (incRingOfIntegers hEF) := by
  constructor
  intro x hx
  rcases isUnit_iff_exists_inv.mp hx with ⟨y, hy⟩
  have hmul : IntermediateField.inclusion hEF x.1 * y.1 = 1 := congrArg Subtype.val hy
  have hx0 : x.1 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hmul
    exact zero_ne_one hmul
  have hy_eq : (y.1 : PadicAlgCl p) = ((x.1⁻¹ : E) : PadicAlgCl p) := by
    have hmul' : (x.1 : PadicAlgCl p) * (y.1 : PadicAlgCl p) = 1 := by
      simpa using congrArg F.val hmul
    have hx0' : (x.1 : PadicAlgCl p) ≠ 0 := by
      intro h0
      exact hx0 (E.val.injective (by simpa using h0))
    calc (y.1 : PadicAlgCl p)
        = (x.1 : PadicAlgCl p)⁻¹ * ((x.1 : PadicAlgCl p) * (y.1 : PadicAlgCl p)) := by
          rw [inv_mul_cancel_left₀ hx0']
      _ = (x.1 : PadicAlgCl p)⁻¹ := by rw [hmul', mul_one]
      _ = ((x.1⁻¹ : E) : PadicAlgCl p) := (map_inv₀ E.val x.1).symm
  have hinv_mem : x.1⁻¹ ∈ ringOfIntegers E := by
    change (PadicAlgCl.valued p).v ((x.1⁻¹ : E) : PadicAlgCl p) ≤ 1
    rw [← hy_eq]
    exact y.2
  refine isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, hinv_mem⟩, ?_⟩
  exact Subtype.ext (mul_inv_cancel₀ hx0)

private lemma norm_sum_le_of_nonarch {ι : Type*} (s : Finset ι) (f : ι → PadicAlgCl p)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c := by
  induction s using Finset.induction_on with
  | empty => simp [hc]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : ‖f a‖ ≤ c := hf a (Finset.mem_insert_self a s)
    have h2 : ‖∑ i ∈ s, f i‖ ≤ c := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact le_trans (PadicAlgCl.isNonarchimedean p (f a) _) (max_le h1 h2)

private lemma mem_ringOfIntegers_iff_isIntegral
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : K) :
    let : Algebra ℤ_[p] K := Algebra.compHom K (algebraMap ℤ_[p] ℚ_[p])
    x ∈ ringOfIntegers K ↔ IsIntegral ℤ_[p] x := by
  let : Algebra ℤ_[p] K := Algebra.compHom K (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [mem_ringOfIntegers_iff_norm_le_one]
  constructor
  · intro hx
    have halg : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
    have hmp_eq : minpoly ℚ_[p] (x : PadicAlgCl p) = minpoly ℚ_[p] x :=
      minpoly.algHom_eq K.val K.val.injective x
    have hsv : spectralValue (minpoly ℚ_[p] x) ≤ 1 := by
      rw [← hmp_eq]
      exact hx
    have hcoeff : ∀ i, ‖(minpoly ℚ_[p] x).coeff i‖ ≤ 1 :=
      (spectralValue_le_one_iff (minpoly.monic halg)).mp hsv
    let liftCoeff : ℕ → ℤ_[p] := fun i => ⟨(minpoly ℚ_[p] x).coeff i, hcoeff i⟩
    let P : Polynomial ℤ_[p] :=
      ∑ i ∈ Finset.range ((minpoly ℚ_[p] x).natDegree + 1),
        Polynomial.monomial i (liftCoeff i)
    have hP_coeff : ∀ i, ((P.coeff i : ℤ_[p]) : ℚ_[p]) = (minpoly ℚ_[p] x).coeff i := by
      intro i
      dsimp [P]
      rw [Polynomial.finsetSum_coeff]
      by_cases hi : i < (minpoly ℚ_[p] x).natDegree + 1
      · rw [Finset.sum_eq_single i]
        · rw [Polynomial.coeff_monomial, if_pos rfl]
        · intro j _ hji
          rw [Polynomial.coeff_monomial, if_neg hji]
        · intro hi'
          exact absurd (Finset.mem_range.mpr hi) hi'
      · have hgt : (minpoly ℚ_[p] x).natDegree < i := by omega
        rw [Finset.sum_eq_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          rfl
        · intro j hj
          have hjlt : j < (minpoly ℚ_[p] x).natDegree + 1 := Finset.mem_range.mp hj
          rw [Polynomial.coeff_monomial, if_neg (by omega)]
    have hP_map : P.map (algebraMap ℤ_[p] ℚ_[p]) = minpoly ℚ_[p] x := by
      ext i
      rw [Polynomial.coeff_map]
      exact hP_coeff i
    have hP_monic : P.Monic := by
      have hm : (P.map (algebraMap ℤ_[p] ℚ_[p])).Monic := hP_map ▸ minpoly.monic halg
      exact Polynomial.monic_of_injective (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p]) hm
    refine ⟨P, hP_monic, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[p], hP_map, minpoly.aeval]
  · rintro ⟨P, hP_monic, hP_eval⟩
    by_contra hlt
    push Not at hlt
    have hdeg : 0 < P.natDegree := by
      by_contra h0
      have hd0 : P.natDegree = 0 := by omega
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hd0
      rw [hP1, Polynomial.eval₂_one] at hP_eval
      exact one_ne_zero hP_eval
    have hsum_eq : (x : PadicAlgCl p) ^ P.natDegree =
        -∑ i ∈ Finset.range P.natDegree,
          ((algebraMap ℤ_[p] ℚ_[p] (P.coeff i) : ℚ_[p]) : PadicAlgCl p) *
            (x : PadicAlgCl p) ^ i := by
      have h0 : Polynomial.eval₂ ((K.val.toRingHom).comp (algebraMap ℤ_[p] K))
          (x : PadicAlgCl p) P = 0 := by
        change Polynomial.eval₂ ((K.val.toRingHom).comp (algebraMap ℤ_[p] K))
          (K.val.toRingHom x) P = 0
        rw [← Polynomial.hom_eval₂ P (algebraMap ℤ_[p] K) K.val.toRingHom x, hP_eval, map_zero]
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_monic.coeff_natDegree,
        map_one, one_mul] at h0
      have hcast : ∀ i, (K.val.toRingHom.comp (algebraMap ℤ_[p] K)) (P.coeff i) =
          ((algebraMap ℤ_[p] ℚ_[p] (P.coeff i) : ℚ_[p]) : PadicAlgCl p) := fun _ => rfl
      simp_rw [hcast] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hnorm_rhs : ‖(x : PadicAlgCl p) ^ P.natDegree‖ ≤ ‖(x : PadicAlgCl p)‖ ^ (P.natDegree - 1) := by
      rw [hsum_eq, norm_neg]
      refine norm_sum_le_of_nonarch _ _ (by positivity) (fun i hi => ?_)
      have hilt : i ≤ P.natDegree - 1 := by
        have := Finset.mem_range.mp hi
        omega
      rw [norm_mul, PadicAlgCl.norm_extends, norm_pow]
      have hci : ‖(algebraMap ℤ_[p] ℚ_[p] (P.coeff i))‖ ≤ 1 := PadicInt.norm_le_one (P.coeff i)
      have hpow : ‖(x : PadicAlgCl p)‖ ^ i ≤ ‖(x : PadicAlgCl p)‖ ^ (P.natDegree - 1) :=
        pow_le_pow_right₀ hlt.le hilt
      calc ‖algebraMap ℤ_[p] ℚ_[p] (P.coeff i)‖ * ‖(x : PadicAlgCl p)‖ ^ i
          ≤ 1 * ‖(x : PadicAlgCl p)‖ ^ i := mul_le_mul_of_nonneg_right hci (by positivity)
        _ = ‖(x : PadicAlgCl p)‖ ^ i := one_mul _
        _ ≤ ‖(x : PadicAlgCl p)‖ ^ (P.natDegree - 1) := hpow
    rw [norm_pow] at hnorm_rhs
    have hstrict : ‖(x : PadicAlgCl p)‖ ^ (P.natDegree - 1) < ‖(x : PadicAlgCl p)‖ ^ P.natDegree :=
      pow_lt_pow_right₀ hlt (by omega)
    linarith

private noncomputable def zpadicToRingOfIntegers
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) : ℤ_[p] →+* ringOfIntegers K where
  toFun a := ⟨algebraMap ℚ_[p] K (algebraMap ℤ_[p] ℚ_[p] a), by
    rw [mem_ringOfIntegers_iff_norm_le_one]
    have hco : ((algebraMap ℚ_[p] K (algebraMap ℤ_[p] ℚ_[p] a) : K) : PadicAlgCl p) =
        ((algebraMap ℤ_[p] ℚ_[p] a : ℚ_[p]) : PadicAlgCl p) := by
      simp
    rw [hco, PadicAlgCl.norm_extends]
    exact PadicInt.norm_le_one a⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma isNoetherian_ringOfIntegers
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] :
    let : Algebra ℤ_[p] (ringOfIntegers K) := (zpadicToRingOfIntegers K).toAlgebra
    IsNoetherian ℤ_[p] (ringOfIntegers K) := by
  let : Algebra ℤ_[p] K := Algebra.compHom K (algebraMap ℤ_[p] ℚ_[p])
  let : Algebra ℤ_[p] (ringOfIntegers K) := (zpadicToRingOfIntegers K).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower ℤ_[p] (ringOfIntegers K) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsIntegralClosure (ringOfIntegers K) ℤ_[p] K := by
    refine ⟨Subtype.val_injective, fun {x} => ?_⟩
    exact ⟨fun hx => ⟨⟨x, (mem_ringOfIntegers_iff_isIntegral K x).mpr hx⟩, rfl⟩,
      fun ⟨y, hy⟩ => hy ▸ (mem_ringOfIntegers_iff_isIntegral K y.1).mp y.2⟩
  exact IsIntegralClosure.isNoetherian ℤ_[p] ℚ_[p] K (ringOfIntegers K)

private lemma isNoetherianRing_ringOfIntegers
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] :
    IsNoetherianRing (ringOfIntegers K) := by
  let : Algebra ℤ_[p] (ringOfIntegers K) := (zpadicToRingOfIntegers K).toAlgebra
  have : IsNoetherian ℤ_[p] (ringOfIntegers K) := isNoetherian_ringOfIntegers K
  exact isNoetherian_of_tower ℤ_[p] this

private lemma p_mem_maximalIdeal (K : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    (p : ringOfIntegers K) ∈ IsLocalRing.maximalIdeal (ringOfIntegers K) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  rcases isUnit_iff_exists_inv.mp hu with ⟨y, hy⟩
  have hmul : (p : PadicAlgCl p) * (y.1 : PadicAlgCl p) = 1 := by
    have h1 := congrArg (fun a : ringOfIntegers K => (a.1 : PadicAlgCl p)) hy
    simpa using h1
  have hnorm : ‖(p : PadicAlgCl p)‖ * ‖(y.1 : PadicAlgCl p)‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  have hp_norm : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    have h := PadicAlgCl.valuation_p p
    have h' := congrArg NNReal.toReal h
    simpa [PadicAlgCl.valuation_coe, one_div] using h'
  have hy_le : ‖(y.1 : PadicAlgCl p)‖ ≤ 1 := (mem_ringOfIntegers_iff_norm_le_one K y.1).mp y.2
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
  rw [hp_norm] at hnorm
  have hle : (p : ℝ)⁻¹ * ‖(y.1 : PadicAlgCl p)‖ ≤ (p : ℝ)⁻¹ * 1 :=
    mul_le_mul_of_nonneg_left hy_le (by positivity)
  linarith

private lemma isDiscreteValuationRing_ringOfIntegers
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] :
    IsDiscreteValuationRing (ringOfIntegers K) := by
  have : IsNoetherianRing (ringOfIntegers K) := isNoetherianRing_ringOfIntegers K
  have hnotfield : ¬ IsField (ringOfIntegers K) := by
    intro hf
    have hp0 : (p : ringOfIntegers K) ≠ 0 := by
      intro h0
      have h1 : (p : PadicAlgCl p) = 0 := by
        simpa using congrArg (fun a : ringOfIntegers K => (a.1 : PadicAlgCl p)) h0
      exact (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero) h1
    have hu : IsUnit (p : ringOfIntegers K) := hf.mul_inv_cancel hp0 |> fun ⟨b, hb⟩ =>
      isUnit_iff_exists_inv.mpr ⟨b, hb⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp (p_mem_maximalIdeal K) hu
  have htfae := IsDiscreteValuationRing.TFAE (ringOfIntegers K) hnotfield
  exact (htfae.out 0 1).mpr (inferInstance : ValuationRing (ringOfIntegers K))

private lemma charP_residueField (K : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    CharP (residueField K) p := by
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : Nat.Prime p)).mpr ?_
  have hp : (p : ringOfIntegers K) ∈ IsLocalRing.maximalIdeal (ringOfIntegers K) :=
    p_mem_maximalIdeal K
  have h0 : IsLocalRing.residue (ringOfIntegers K) (p : ringOfIntegers K) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr hp
  simpa using h0

private lemma finite_residueField
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] :
    Finite (residueField K) := by
  let : Algebra ℤ_[p] (ringOfIntegers K) := (zpadicToRingOfIntegers K).toAlgebra
  have hnoeth : IsNoetherian ℤ_[p] (ringOfIntegers K) := isNoetherian_ringOfIntegers K
  obtain ⟨S, hS⟩ := hnoeth.noetherian ⊤
  have : CharP (residueField K) p := charP_residueField K
  let : Algebra (ZMod p) (residueField K) := ZMod.algebra (residueField K) p
  have hspan : Submodule.span (ZMod p) ((IsLocalRing.residue (ringOfIntegers K)) '' (S : Set (ringOfIntegers K))) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hmem : ∀ z : ringOfIntegers K,
        IsLocalRing.residue (ringOfIntegers K) z ∈
          Submodule.span (ZMod p) ((IsLocalRing.residue (ringOfIntegers K)) '' (S : Set (ringOfIntegers K))) := by
      intro z
      have hz : z ∈ Submodule.span ℤ_[p] (S : Set (ringOfIntegers K)) := hS.symm ▸ trivial
      induction hz using Submodule.span_induction with
      | mem s hs =>
        exact Submodule.subset_span ⟨s, hs, rfl⟩
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add a b _ _ iha ihb =>
        rw [map_add]
        exact Submodule.add_mem _ iha ihb
      | smul c a _ iha =>
        have hspec : c - (ZMod.cast (PadicInt.toZMod c) : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
          PadicInt.toZMod_spec c
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hspec
        obtain ⟨d, hd⟩ := hspec
        have hc : c = (ZMod.cast (PadicInt.toZMod c) : ℤ_[p]) + (p : ℤ_[p]) * d := by
          linear_combination hd
        have hres_c : IsLocalRing.residue (ringOfIntegers K) (algebraMap ℤ_[p] (ringOfIntegers K) c) =
            algebraMap (ZMod p) (residueField K) (PadicInt.toZMod c) := by
          conv_lhs => rw [hc]
          rw [map_add, map_add, map_mul, map_mul, map_natCast, map_natCast]
          have hp0 : (p : residueField K) = 0 := CharP.cast_eq_zero (residueField K) p
          rw [hp0, zero_mul, add_zero]
          have hcast : ((ZMod.cast (PadicInt.toZMod c) : ℤ_[p])) = (((PadicInt.toZMod c).val : ℕ) : ℤ_[p]) :=
            ZMod.cast_eq_val (PadicInt.toZMod c)
          rw [hcast, map_natCast, map_natCast]
          have hzm : (((PadicInt.toZMod c).val : ℕ) : ZMod p) = PadicInt.toZMod c :=
            ZMod.natCast_zmod_val _
          conv_rhs => rw [← hzm]
          rw [map_natCast]
        have hsmul : IsLocalRing.residue (ringOfIntegers K) (c • a) =
            (PadicInt.toZMod c) • IsLocalRing.residue (ringOfIntegers K) a := by
          rw [Algebra.smul_def, map_mul, hres_c, Algebra.smul_def]
        rw [hsmul]
        exact Submodule.smul_mem _ _ iha
    exact hmem x
  have hfin_mod : Module.Finite (ZMod p) (residueField K) :=
    Module.Finite.of_fg_top ⟨S.image (IsLocalRing.residue (ringOfIntegers K)), by simpa using hspan⟩
  exact Module.finite_of_finite (ZMod p)

private lemma ramificationIdx_mul_inertiaDeg
    {E F : IntermediateField ℚ_[p] (PadicAlgCl p)} (hEF : E ≤ F) [FiniteDimensional ℚ_[p] F] :
    ramificationIdx hEF * inertiaDeg hEF = extDeg hEF := by
  have : FiniteDimensional ℚ_[p] E :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hEF).toLinearMap
      (IntermediateField.inclusion hEF).injective
  let : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  let : Algebra (ringOfIntegers E) (ringOfIntegers F) := (incRingOfIntegers hEF).toAlgebra
  let : Algebra ℤ_[p] (ringOfIntegers E) := (zpadicToRingOfIntegers E).toAlgebra
  let : Algebra ℤ_[p] (ringOfIntegers F) := (zpadicToRingOfIntegers F).toAlgebra
  have : IsScalarTower ℤ_[p] (ringOfIntegers E) (ringOfIntegers F) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsLocalHom (incRingOfIntegers hEF) := isLocalHom_inc hEF
  have : IsDiscreteValuationRing (ringOfIntegers E) := isDiscreteValuationRing_ringOfIntegers E
  have : IsDiscreteValuationRing (ringOfIntegers F) := isDiscreteValuationRing_ringOfIntegers F
  have : Module.Finite ℤ_[p] (ringOfIntegers F) :=
    Module.Finite.of_fg_top ((isNoetherian_ringOfIntegers F).noetherian ⊤)
  have : Module.Finite (ringOfIntegers E) (ringOfIntegers F) :=
    Module.Finite.of_restrictScalars_finite ℤ_[p] (ringOfIntegers E) (ringOfIntegers F)
  have hinj : Function.Injective (algebraMap (ringOfIntegers E) (ringOfIntegers F)) := by
    intro a b hab
    ext
    exact congrArg (fun x : ringOfIntegers F => (x.1 : PadicAlgCl p)) hab
  have : Module.Flat (ringOfIntegers E) (ringOfIntegers F) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro x ⟨⟨r, hr⟩, hrx⟩
    rw [Submodule.mem_bot]
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    have hmul : algebraMap (ringOfIntegers E) (ringOfIntegers F) r * x = 0 := by
      change r • x = 0 at hrx
      rw [Algebra.smul_def] at hrx
      exact hrx
    have hrF : algebraMap (ringOfIntegers E) (ringOfIntegers F) r ≠ 0 := by
      intro h0
      exact hr0 (hinj (h0.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hmul).resolve_left hrF
  let pE : Ideal (ringOfIntegers E) := IsLocalRing.maximalIdeal (ringOfIntegers E)
  let qF : Ideal (ringOfIntegers F) := IsLocalRing.maximalIdeal (ringOfIntegers F)
  have hlo : qF.LiesOver pE := by
    constructor
    ext x
    simp [Ideal.mem_comap, pE, qF, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have huniq : ∀ P : pE.primesOver (ringOfIntegers F), P.1 = qF := by
    intro P
    have hPprime : P.1.IsPrime := P.2.1
    have hPlo : P.1.LiesOver pE := P.2.2
    have hPne : P.1 ≠ ⊥ := by
      intro hbot
      have hp_mem : (p : ringOfIntegers E) ∈ pE := p_mem_maximalIdeal E
      rw [hPlo.over, hbot, Ideal.mem_comap, Ideal.mem_bot] at hp_mem
      have hp0 : (p : ringOfIntegers E) = 0 := hinj (by simpa using hp_mem)
      have h1 : (p : PadicAlgCl p) = 0 := by
        simpa using congrArg (fun a : ringOfIntegers E => (a.1 : PadicAlgCl p)) hp0
      exact (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero) h1
    exact IsLocalRing.eq_maximalIdeal (hPprime.isMaximal hPne)
  let : Unique (pE.primesOver (ringOfIntegers F)) :=
    { default := ⟨qF, inferInstance, hlo⟩
      uniq := fun P => Subtype.ext (huniq P) }
  have hsum := Ideal.sum_ramification_inertia_eq_finrank pE (ringOfIntegers F)
  rw [Fintype.sum_unique] at hsum
  have hq_inertia : qF.inertiaDeg (ringOfIntegers E) = inertiaDeg hEF := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal pE qF]
    let : Algebra (residueField E) (residueField F) := (incResidueField hEF).toAlgebra
    let : Module (residueField E) (residueField F) := (incResidueField hEF).toAlgebra.toModule
    refine Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) (RingEquiv.refl _) ?_
    ext x
    change Ideal.Quotient.mk qF (incRingOfIntegers hEF x) =
      incResidueField hEF (IsLocalRing.residue (ringOfIntegers E) x)
    exact (IsLocalRing.ResidueField.map_residue (incRingOfIntegers hEF) x).symm
  have hfinrank_eq : Module.finrank (ringOfIntegers E) (ringOfIntegers F) = extDeg hEF := by
    let : Algebra (ringOfIntegers E) F :=
      ((IntermediateField.inclusion hEF).toRingHom.comp (algebraMap (ringOfIntegers E) E)).toAlgebra
    have : IsScalarTower (ringOfIntegers E) E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower (ringOfIntegers E) (ringOfIntegers F) F :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : FaithfulSMul (ringOfIntegers E) (ringOfIntegers F) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    have : Algebra.IsAlgebraic (ringOfIntegers E) (ringOfIntegers F) := by
      have : Algebra.IsIntegral (ringOfIntegers E) (ringOfIntegers F) :=
        Algebra.IsIntegral.of_finite _ _
      exact Algebra.IsIntegral.isAlgebraic
    exact (IsFractionRing.finrank_eq (ringOfIntegers E) E (ringOfIntegers F) F).symm
  rw [← hq_inertia, ← hfinrank_eq]
  exact hsum

private lemma extDeg_pos {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (hEF : E ≤ F) [FiniteDimensional ℚ_[p] F] : 0 < extDeg hEF := by
  have : FiniteDimensional ℚ_[p] E :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hEF).toLinearMap
      (IntermediateField.inclusion hEF).injective
  let : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FiniteDimensional E F := FiniteDimensional.right ℚ_[p] E F
  exact Module.finrank_pos

private lemma inertiaDeg_pos {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (hEF : E ≤ F) [FiniteDimensional ℚ_[p] F] : 0 < inertiaDeg hEF := by
  have : Finite (residueField F) := finite_residueField F
  let : Module (residueField E) (residueField F) := (incResidueField hEF).toAlgebra.toModule
  have : FiniteDimensional (residueField E) (residueField F) := Module.Finite.of_finite
  exact Module.finrank_pos

private lemma inertiaDeg_le_extDeg {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (hEF : E ≤ F) [FiniteDimensional ℚ_[p] F] : inertiaDeg hEF ≤ extDeg hEF := by
  have hmul := ramificationIdx_mul_inertiaDeg hEF
  have hpos := extDeg_pos hEF
  have he_pos : 0 < ramificationIdx hEF := by
    by_contra h0
    have he0 : ramificationIdx hEF = 0 := by omega
    rw [he0, zero_mul] at hmul
    omega
  nlinarith

private lemma isTotallyRamified_of_inertiaDeg_eq_one
    {E F : IntermediateField ℚ_[p] (PadicAlgCl p)} (hEF : E ≤ F) [FiniteDimensional ℚ_[p] F]
    (hf : inertiaDeg hEF = 1) : IsTotallyRamified hEF := by
  have hmul := ramificationIdx_mul_inertiaDeg hEF
  rw [hf, mul_one] at hmul
  exact ⟨hmul, hf⟩

private lemma isUnramified_of_inertiaDeg_eq_extDeg
    {E F : IntermediateField ℚ_[p] (PadicAlgCl p)} (hEF : E ≤ F) [FiniteDimensional ℚ_[p] F]
    (hf : inertiaDeg hEF = extDeg hEF) : IsUnramified hEF := by
  have hmul := ramificationIdx_mul_inertiaDeg hEF
  have hpos := extDeg_pos hEF
  have he1 : ramificationIdx hEF = 1 := by
    rw [hf] at hmul
    exact Nat.eq_of_mul_eq_mul_right hpos (by simpa using hmul)
  have : Finite (residueField E) := by
    have : FiniteDimensional ℚ_[p] E :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hEF).toLinearMap
        (IntermediateField.inclusion hEF).injective
    exact finite_residueField E
  have : Finite (residueField F) := finite_residueField F
  let : Algebra (residueField E) (residueField F) := (incResidueField hEF).toAlgebra
  let : Module (residueField E) (residueField F) := (incResidueField hEF).toAlgebra.toModule
  have : FiniteDimensional (residueField E) (residueField F) := Module.Finite.of_finite
  have : Algebra.IsAlgebraic (residueField E) (residueField F) :=
    Algebra.IsAlgebraic.of_finite _ _
  exact ⟨he1, hf, inferInstance⟩

private lemma inertiaDeg_tower {A B C : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (hAB : A ≤ B) (hBC : B ≤ C) [FiniteDimensional ℚ_[p] C] :
    inertiaDeg (hAB.trans hBC) = inertiaDeg hAB * inertiaDeg hBC := by
  have : FiniteDimensional ℚ_[p] B :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hBC).toLinearMap
      (IntermediateField.inclusion hBC).injective
  have : Finite (residueField B) := finite_residueField B
  have : Finite (residueField C) := finite_residueField C
  let : Algebra (residueField A) (residueField B) := (incResidueField hAB).toAlgebra
  let : Algebra (residueField B) (residueField C) := (incResidueField hBC).toAlgebra
  let : Algebra (residueField A) (residueField C) := (incResidueField (hAB.trans hBC)).toAlgebra
  let : Module (residueField A) (residueField B) := (incResidueField hAB).toAlgebra.toModule
  let : Module (residueField B) (residueField C) := (incResidueField hBC).toAlgebra.toModule
  let : Module (residueField A) (residueField C) := (incResidueField (hAB.trans hBC)).toAlgebra.toModule
  have : IsScalarTower (residueField A) (residueField B) (residueField C) := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    change incResidueField (hAB.trans hBC) (IsLocalRing.residue _ a) =
      incResidueField hBC (incResidueField hAB (IsLocalRing.residue _ a))
    simp only [incResidueField, IsLocalRing.ResidueField.map_residue]
    rfl
  have : FiniteDimensional (residueField A) (residueField B) := Module.Finite.of_finite
  have : FiniteDimensional (residueField B) (residueField C) := Module.Finite.of_finite
  exact (Module.finrank_mul_finrank (residueField A) (residueField B) (residueField C)).symm

private lemma natCard_residueField_eq_pow {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (hEF : E ≤ F) [FiniteDimensional ℚ_[p] F] :
    Nat.card (residueField F) = Nat.card (residueField E) ^ inertiaDeg hEF := by
  have : FiniteDimensional ℚ_[p] E :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hEF).toLinearMap
      (IntermediateField.inclusion hEF).injective
  have : Finite (residueField E) := finite_residueField E
  have : Finite (residueField F) := finite_residueField F
  let : Module (residueField E) (residueField F) := (incResidueField hEF).toAlgebra.toModule
  have : FiniteDimensional (residueField E) (residueField F) := Module.Finite.of_finite
  exact Module.natCard_eq_pow_finrank (K := residueField E) (V := residueField F)

private lemma norm_algEquiv_eq {E M : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (hEM : E ≤ M) (g : let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
      M ≃ₐ[E] M) (x : M) :
    ‖((g x : M) : PadicAlgCl p)‖ = ‖(x : PadicAlgCl p)‖ := by
  let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] E M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let gQ : M ≃ₐ[ℚ_[p]] M := g.restrictScalars ℚ_[p]
  have hmp : minpoly ℚ_[p] ((g x : M) : PadicAlgCl p) = minpoly ℚ_[p] (x : PadicAlgCl p) := by
    change minpoly ℚ_[p] (M.val (g x)) = minpoly ℚ_[p] (M.val x)
    rw [minpoly.algHom_eq M.val M.val.injective (g x),
      minpoly.algHom_eq M.val M.val.injective x]
    exact minpoly.algEquiv_eq gQ x
  change spectralNorm ℚ_[p] (PadicAlgCl p) ((g x : M) : PadicAlgCl p) =
    spectralNorm ℚ_[p] (PadicAlgCl p) (x : PadicAlgCl p)
  rw [spectralNorm, spectralNorm, hmp]

private noncomputable def redRingAut {E M : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (hEM : E ≤ M) (g : let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
      M ≃ₐ[E] M) :
    ringOfIntegers M ≃+* ringOfIntegers M := by
  let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
  exact
  { toFun := fun a => ⟨g a.1, by
      rw [mem_ringOfIntegers_iff_norm_le_one, norm_algEquiv_eq hEM g a.1,
        ← mem_ringOfIntegers_iff_norm_le_one]
      exact a.2⟩
    invFun := fun a => ⟨g.symm a.1, by
      rw [mem_ringOfIntegers_iff_norm_le_one, norm_algEquiv_eq hEM g.symm a.1,
        ← mem_ringOfIntegers_iff_norm_le_one]
      exact a.2⟩
    left_inv := fun a => by apply Subtype.ext; exact g.symm_apply_apply a.1
    right_inv := fun a => by apply Subtype.ext; exact g.apply_symm_apply a.1
    map_mul' := fun a b => by apply Subtype.ext; exact map_mul g a.1 b.1
    map_add' := fun a b => by apply Subtype.ext; exact map_add g a.1 b.1 }

private noncomputable def redAlgEquiv {E M : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (hEM : E ≤ M) (g : let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
      M ≃ₐ[E] M) :
    let : Algebra (residueField E) (residueField M) := (incResidueField hEM).toAlgebra
    residueField M ≃ₐ[residueField E] residueField M := by
  let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
  let : Algebra (residueField E) (residueField M) := (incResidueField hEM).toAlgebra
  refine AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv (redRingAut hEM g)) ?_
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  change IsLocalRing.ResidueField.mapEquiv (redRingAut hEM g)
      (incResidueField hEM (IsLocalRing.residue (ringOfIntegers E) a)) =
    incResidueField hEM (IsLocalRing.residue (ringOfIntegers E) a)
  simp only [incResidueField, IsLocalRing.ResidueField.map_residue,
    IsLocalRing.ResidueField.mapEquiv_apply]
  congr 1
  apply Subtype.ext
  change g (IntermediateField.inclusion hEM a.1) = IntermediateField.inclusion hEM a.1
  exact g.commutes a.1

private lemma redAlgEquiv_residue {E M : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (hEM : E ≤ M) (g : let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
      M ≃ₐ[E] M) (a : ringOfIntegers M) :
    redAlgEquiv hEM g (IsLocalRing.residue (ringOfIntegers M) a) =
      IsLocalRing.residue (ringOfIntegers M) (redRingAut hEM g a) := by
  dsimp [redAlgEquiv]
  exact IsLocalRing.ResidueField.map_residue _ a

private noncomputable def redHom {E M : IntermediateField ℚ_[p] (PadicAlgCl p)} (hEM : E ≤ M) :
    let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
    let : Algebra (residueField E) (residueField M) := (incResidueField hEM).toAlgebra
    (M ≃ₐ[E] M) →* (residueField M ≃ₐ[residueField E] residueField M) := by
  let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
  let : Algebra (residueField E) (residueField M) := (incResidueField hEM).toAlgebra
  exact
  { toFun := redAlgEquiv hEM
    map_one' := by
      ext x
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
      rw [redAlgEquiv_residue]
      rfl
    map_mul' := fun g h => by
      ext x
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
      change redAlgEquiv hEM (g * h) (IsLocalRing.residue _ a) =
        redAlgEquiv hEM g (redAlgEquiv hEM h (IsLocalRing.residue _ a))
      rw [redAlgEquiv_residue, redAlgEquiv_residue, redAlgEquiv_residue]
      rfl }

private lemma surjective_redHom {E M : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (hEM : E ≤ M) [FiniteDimensional ℚ_[p] M]
    (hgal : let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
      IsGalois E M) :
    Function.Surjective (redHom hEM) := by
  let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
  let : Algebra (residueField E) (residueField M) := (incResidueField hEM).toAlgebra
  have : IsScalarTower ℚ_[p] E M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FiniteDimensional ℚ_[p] E :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hEM).toLinearMap
      (IntermediateField.inclusion hEM).injective
  have : FiniteDimensional E M := FiniteDimensional.right ℚ_[p] E M
  have : Finite (residueField E) := finite_residueField E
  have : Finite (residueField M) := finite_residueField M
  let : Fintype (M ≃ₐ[E] M) := Fintype.ofFinite _
  intro φ
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (residueField M)ˣ)
  obtain ⟨α, hα⟩ := IsLocalRing.residue_surjective (u : residueField M)
  let P : Polynomial M := ∏ g : M ≃ₐ[E] M, (Polynomial.X - Polynomial.C (g α.1))
  have hP_fixed : ∀ h : M ≃ₐ[E] M, P.map h.toRingHom = P := by
    intro h
    dsimp [P]
    rw [Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hP_coeff_E : ∀ i, ∃ c : E, IntermediateField.inclusion hEM c = P.coeff i := by
    intro i
    have hfix : ∀ h : M ≃ₐ[E] M, h (P.coeff i) = P.coeff i := by
      intro h
      have := congrArg (fun Q : Polynomial M => Q.coeff i) (hP_fixed h)
      simpa [Polynomial.coeff_map] using this
    have hmem : P.coeff i ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[E] M)) :=
      fun h => hfix h.1
    rw [IsGalois.fixedField_top] at hmem
    exact hmem
  have hP_int : ∀ i, P.coeff i ∈ ringOfIntegers M := by
    let P0 : Polynomial (ringOfIntegers M) :=
      ∏ g : M ≃ₐ[E] M, (Polynomial.X - Polynomial.C (redRingAut hEM g α))
    have hmap : P0.map (ringOfIntegers M).subtype = P := by
      dsimp [P0, P]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl (fun g _ => ?_)
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    intro i
    rw [← hmap, Polynomial.coeff_map]
    exact (P0.coeff i).2
  let coeffE : ℕ → ringOfIntegers E := fun i =>
    ⟨(hP_coeff_E i).choose, by
      rw [mem_ringOfIntegers_iff_norm_le_one]
      have heq := (hP_coeff_E i).choose_spec
      have hco : (((hP_coeff_E i).choose : E) : PadicAlgCl p) = ((P.coeff i : M) : PadicAlgCl p) := by
        simpa using congrArg M.val heq
      rw [hco, ← mem_ringOfIntegers_iff_norm_le_one]
      exact hP_int i⟩
  let P_E : Polynomial (ringOfIntegers E) :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (coeffE i)
  have hP_E_map : P_E.map (incRingOfIntegers hEM) =
      ∏ g : M ≃ₐ[E] M, (Polynomial.X - Polynomial.C (redRingAut hEM g α)) := by
    apply Polynomial.map_injective (ringOfIntegers M).subtype Subtype.val_injective
    rw [Polynomial.map_map]
    have hprod : (∏ g : M ≃ₐ[E] M, (Polynomial.X - Polynomial.C (redRingAut hEM g α))).map
        (ringOfIntegers M).subtype = P := by
      dsimp [P]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl (fun g _ => ?_)
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    rw [hprod]
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_map]
    dsimp [P_E]
    rw [Polynomial.finsetSum_coeff]
    by_cases hi : i < P.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · rw [Polynomial.coeff_monomial, if_pos rfl]
        exact (hP_coeff_E i).choose_spec
      · intro j _ hji
        rw [Polynomial.coeff_monomial, if_neg hji]
      · intro hi'
        exact absurd (Finset.mem_range.mpr hi) hi'
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        rfl
      · intro j hj
        have hjlt : j < P.natDegree + 1 := Finset.mem_range.mp hj
        rw [Polynomial.coeff_monomial, if_neg (by omega)]
  let Pbar : Polynomial (residueField E) := P_E.map (IsLocalRing.residue (ringOfIntegers E))
  have hPbar_map : Pbar.map (incResidueField hEM) =
      ∏ g : M ≃ₐ[E] M, (Polynomial.X - Polynomial.C (redHom hEM g (u : residueField M))) := by
    dsimp [Pbar]
    rw [Polynomial.map_map]
    have hcomp : (incResidueField hEM).comp (IsLocalRing.residue (ringOfIntegers E)) =
        (IsLocalRing.residue (ringOfIntegers M)).comp (incRingOfIntegers hEM) := by
      ext a
      simp [incResidueField, IsLocalRing.ResidueField.map_residue]
    rw [hcomp, ← Polynomial.map_map, hP_E_map, Polynomial.map_prod]
    refine Finset.prod_congr rfl (fun g _ => ?_)
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    rw [← hα]
    exact (redAlgEquiv_residue hEM g α).symm
  have hu_root : Polynomial.aeval (u : residueField M) Pbar = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    change Polynomial.eval (u : residueField M) (Pbar.map (incResidueField hEM)) = 0
    rw [hPbar_map, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : M ≃ₐ[E] M)) ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_one,
      AlgEquiv.one_apply, sub_self]
  have hphi_root : Polynomial.aeval (φ (u : residueField M)) Pbar = 0 := by
    change Polynomial.aeval (φ.toAlgHom (u : residueField M)) Pbar = 0
    rw [Polynomial.aeval_algHom_apply, hu_root, map_zero]
  rw [Polynomial.aeval_def, ← Polynomial.eval_map] at hphi_root
  change Polynomial.eval (φ (u : residueField M)) (Pbar.map (incResidueField hEM)) = 0 at hphi_root
  rw [hPbar_map, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hphi_root
  obtain ⟨g, _, hg⟩ := hphi_root
  have hgu : redHom hEM g (u : residueField M) = φ (u : residueField M) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hg
    exact hg.symm
  refine ⟨g, ?_⟩
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hu (Units.mk0 x hx))
    have hxk : (u : residueField M) ^ k = x := by
      have := congrArg Units.val hk
      simpa using this
    rw [← hxk, map_zpow₀, map_zpow₀, hgu]

private def rootsSet (n : ℕ) : Set (PadicAlgCl p) := {ζ : PadicAlgCl p | ζ ^ n = 1}

private noncomputable def adjoinRoots
    (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ) :
    IntermediateField ℚ_[p] (PadicAlgCl p) :=
  E ⊔ IntermediateField.adjoin ℚ_[p] (rootsSet n)

private lemma rootsSet_eq_rootSet {n : ℕ} (hn : 0 < n) :
    rootsSet (p := p) n = Polynomial.rootSet (Polynomial.X ^ n - 1 : Polynomial ℚ_[p]) (PadicAlgCl p) := by
  ext ζ
  have hne : (Polynomial.X ^ n - 1 : Polynomial ℚ_[p]) ≠ 0 := by
    rw [show (1 : Polynomial ℚ_[p]) = Polynomial.C 1 from (Polynomial.C_1).symm]
    exact Polynomial.X_pow_sub_C_ne_zero hn 1
  rw [Polynomial.mem_rootSet_of_ne hne]
  simp [rootsSet, Polynomial.aeval_def, sub_eq_zero]

private lemma rootsSet_finite {n : ℕ} (hn : 0 < n) : (rootsSet (p := p) n).Finite := by
  have hne : (Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)) ≠ 0 := by
    rw [show (1 : Polynomial (PadicAlgCl p)) = Polynomial.C 1 from (Polynomial.C_1).symm]
    exact Polynomial.X_pow_sub_C_ne_zero hn 1
  have hsub : rootsSet (p := p) n ⊆
      ((Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)).roots.toFinset : Set (PadicAlgCl p)) := by
    intro ζ hζ
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      sub_eq_zero]
    exact hζ
  exact (Finset.finite_toSet _).subset hsub

private lemma finiteDimensional_adjoinRoots
    (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E]
    {n : ℕ} (hn : 0 < n) :
    FiniteDimensional ℚ_[p] (adjoinRoots E n) := by
  unfold adjoinRoots
  have : Finite (rootsSet (p := p) n) := (rootsSet_finite hn).to_subtype
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (rootsSet (p := p) n)) :=
    IntermediateField.finiteDimensional_adjoin (fun ζ _ => Algebra.IsIntegral.isIntegral ζ)
  exact IntermediateField.finiteDimensional_sup E _

private lemma normal_adjoin_rootsSet {n : ℕ} (hn : 0 < n) :
    Normal ℚ_[p] (IntermediateField.adjoin ℚ_[p] (rootsSet (p := p) n)) := by
  rw [rootsSet_eq_rootSet hn]
  have : Polynomial.IsSplittingField ℚ_[p]
      (IntermediateField.adjoin ℚ_[p]
        (Polynomial.rootSet (Polynomial.X ^ n - 1 : Polynomial ℚ_[p]) (PadicAlgCl p)))
      (Polynomial.X ^ n - 1 : Polynomial ℚ_[p]) :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  exact Normal.of_isSplittingField (Polynomial.X ^ n - 1 : Polynomial ℚ_[p])

private lemma adjoinRoots_unramified
    (M : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] M] [Normal ℚ_[p] M]
    {d : ℕ} (hd : 0 < d) :
    let q := Nat.card (residueField M)
    let F := adjoinRoots M (q ^ d - 1)
    let hMF : M ≤ F := le_sup_left
    let : Algebra M F := (IntermediateField.inclusion hMF).toRingHom.toAlgebra
    FiniteDimensional ℚ_[p] F ∧
    Normal ℚ_[p] F ∧
    inertiaDeg hMF = d ∧
    extDeg hMF = d ∧
    Function.Injective (redHom hMF) := by
  have : CharP (residueField M) p := charP_residueField M
  have : Finite (residueField M) := finite_residueField M
  set q : ℕ := Nat.card (residueField M)
  have hq_gt1 : 1 < q := Finite.one_lt_card
  have hp_dvd_q : p ∣ q := by
    let : Algebra (ZMod p) (residueField M) := ZMod.algebra (residueField M) p
    have : FiniteDimensional (ZMod p) (residueField M) := Module.Finite.of_finite
    have hcard : q = p ^ Module.finrank (ZMod p) (residueField M) := by
      simpa [q, ZMod.card] using Module.natCard_eq_pow_finrank (K := ZMod p) (V := residueField M)
    rw [hcard]
    exact dvd_pow_self p Module.finrank_pos.ne'
  set n : ℕ := q ^ d - 1
  have hqd_gt1 : 1 < q ^ d := one_lt_pow₀ hq_gt1 hd.ne'
  have hn_pos : 0 < n := by omega
  have hn_add : n + 1 = q ^ d := by omega
  let F := adjoinRoots M n
  have hMF : M ≤ F := le_sup_left
  let : Algebra M F := (IntermediateField.inclusion hMF).toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] M F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hfinF : FiniteDimensional ℚ_[p] F := finiteDimensional_adjoinRoots M hn_pos
  have : Normal ℚ_[p] (IntermediateField.adjoin ℚ_[p] (rootsSet (p := p) n)) :=
    normal_adjoin_rootsSet hn_pos
  have hnormF : Normal ℚ_[p] F :=
    show Normal ℚ_[p] ↥(M ⊔ IntermediateField.adjoin ℚ_[p] (rootsSet (p := p) n)) from inferInstance
  have : FiniteDimensional M F := FiniteDimensional.right ℚ_[p] M F
  have : CharP (residueField F) p := charP_residueField F
  have : Finite (residueField F) := finite_residueField F
  let : Algebra (residueField M) (residueField F) := (incResidueField hMF).toAlgebra
  let : Module (residueField M) (residueField F) := (incResidueField hMF).toAlgebra.toModule
  have hP0 : (Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero hn_pos 1
  have hsep_alg : (Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hn_pos.ne') one_ne_zero
  have hsplit_alg : (Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)).Splits :=
    IsAlgClosed.splits _
  have hroots_card : (Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)).roots.card = n := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit_alg,
      show (1 : Polynomial (PadicAlgCl p)) = Polynomial.C 1 from (Polynomial.C_1).symm,
      Polynomial.natDegree_X_pow_sub_C]
  have hroot_mem_F : ∀ ζ ∈ (Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)).roots, ζ ∈ F := by
    intro ζ hζ
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot] at hζ
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      sub_eq_zero] at hζ
    have hle : IntermediateField.adjoin ℚ_[p] (rootsSet (p := p) n) ≤ F := le_sup_right
    exact hle (IntermediateField.subset_adjoin ℚ_[p] (rootsSet n) hζ)
  have hroot_norm : ∀ ζ : PadicAlgCl p, ζ ^ n = 1 → ‖ζ‖ = 1 := by
    intro ζ hζ
    have hpow : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hζ, norm_one]
    have h0 : 0 ≤ ‖ζ‖ := norm_nonneg ζ
    exact (pow_eq_one_iff_of_nonneg h0 hn_pos.ne').mp hpow
  let mkRoot : {ζ : PadicAlgCl p // ζ ∈ (Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)).roots.toFinset} →
      ringOfIntegers F := fun ζ =>
    ⟨⟨ζ.1, hroot_mem_F ζ.1 (Multiset.mem_toFinset.mp ζ.2)⟩, by
      rw [mem_ringOfIntegers_iff_norm_le_one]
      have hζ : ζ.1 ^ n = 1 := by
        have := (Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp ζ.2)
        simpa [Polynomial.IsRoot, sub_eq_zero] using this
      exact (hroot_norm ζ.1 hζ).le⟩
  have hmkRoot_inj : Function.Injective mkRoot := fun a b hab =>
    Subtype.ext (congrArg (fun x : ringOfIntegers F => (x.1 : PadicAlgCl p)) hab)
  let S_fin : Finset (ringOfIntegers F) :=
    (Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)).roots.toFinset.attach.image mkRoot
  have hS_card : S_fin.card = n := by
    dsimp [S_fin]
    rw [Finset.card_image_of_injective _ hmkRoot_inj, Finset.card_attach,
      Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep_alg), hroots_card]
  have hpoly_OF : (Polynomial.X ^ n - 1 : Polynomial (ringOfIntegers F)) =
      ∏ ζ ∈ S_fin, (Polynomial.X - Polynomial.C ζ) := by
    let φ : ringOfIntegers F →+* PadicAlgCl p := F.val.toRingHom.comp (ringOfIntegers F).subtype
    have hφ_inj : Function.Injective φ := F.val.injective.comp Subtype.val_injective
    apply Polynomial.map_injective φ hφ_inj
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_prod]
    have hprod_eq : ∏ ζ ∈ S_fin, Polynomial.map φ (Polynomial.X - Polynomial.C ζ) =
        ((Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)).roots.map
          (fun r => Polynomial.X - Polynomial.C r)).prod := by
      have h1 : ∏ ζ ∈ S_fin, Polynomial.map φ (Polynomial.X - Polynomial.C ζ) =
          ∏ r ∈ (Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)).roots.toFinset,
            (Polynomial.X - Polynomial.C r) := by
        dsimp [S_fin]
        rw [Finset.prod_image (fun a _ b _ hab => hmkRoot_inj hab)]
        have hstep : ∀ r ∈ (Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)).roots.toFinset.attach,
            Polynomial.map φ (Polynomial.X - Polynomial.C (mkRoot r)) =
              Polynomial.X - Polynomial.C r.1 := fun r _ => by
          simp [φ, mkRoot, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        rw [Finset.prod_congr rfl hstep]
        exact Finset.prod_attach _ (fun r => Polynomial.X - Polynomial.C r)
      rw [h1, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hsep_alg)]
    rw [hprod_eq]
    have hmonic : (Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)).Monic :=
      Polynomial.monic_X_pow_sub_C 1 hn_pos.ne'
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      (by rw [hroots_card,
        show (1 : Polynomial (PadicAlgCl p)) = Polynomial.C 1 from (Polynomial.C_1).symm,
        Polynomial.natDegree_X_pow_sub_C])).symm
  have hnot_dvd : ¬ p ∣ n := by
    intro hdvd
    have hpdvd_qd : p ∣ q ^ d := dvd_pow hp_dvd_q hd.ne'
    have h1 : p ∣ 1 := by
      have := Nat.dvd_sub hpdvd_qd hdvd
      rwa [show q ^ d - n = 1 by omega] at this
    exact (Fact.out : Nat.Prime p).not_dvd_one h1
  have hsep_res : (Polynomial.X ^ n - 1 : Polynomial (residueField F)).Separable :=
    Polynomial.separable_X_pow_sub_C' p n (1 : residueField F) hnot_dvd one_ne_zero
  have hpoly_res : (Polynomial.X ^ n - 1 : Polynomial (residueField F)) =
      ∏ ζ ∈ S_fin, (Polynomial.X - Polynomial.C (IsLocalRing.residue (ringOfIntegers F) ζ)) := by
    have := congrArg (Polynomial.map (IsLocalRing.residue (ringOfIntegers F))) hpoly_OF
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_prod, Polynomial.map_C] using this
  have hres_inj : Set.InjOn (IsLocalRing.residue (ringOfIntegers F)) (S_fin : Set (ringOfIntegers F)) := by
    have hroots_eq : (Polynomial.X ^ n - 1 : Polynomial (residueField F)).roots =
        S_fin.val.map (IsLocalRing.residue (ringOfIntegers F)) := by
      rw [hpoly_res, Finset.prod_eq_multiset_prod,
        show (S_fin.val.map (fun ζ => Polynomial.X - Polynomial.C (IsLocalRing.residue (ringOfIntegers F) ζ))) =
          (S_fin.val.map (IsLocalRing.residue (ringOfIntegers F))).map (fun a => Polynomial.X - Polynomial.C a) by
            rw [Multiset.map_map]; rfl,
        Polynomial.roots_multiset_prod_X_sub_C]
    have hnodup : (S_fin.val.map (IsLocalRing.residue (ringOfIntegers F))).Nodup := by
      rw [← hroots_eq]
      exact Polynomial.nodup_roots hsep_res
    intro a ha b hb hab
    by_contra hne
    have h1 : a ∈ S_fin.val := ha
    have h2 : b ∈ S_fin.val.erase a := (Multiset.mem_erase_of_ne (Ne.symm hne)).mpr hb
    have hcons := Multiset.cons_erase h1
    rw [← hcons, Multiset.map_cons, Multiset.nodup_cons] at hnodup
    exact hnodup.1 (hab ▸ Multiset.mem_map_of_mem _ h2)
  have hd_le_f : d ≤ inertiaDeg hMF := by
    have himg_card : (S_fin.image (IsLocalRing.residue (ringOfIntegers F))).card = n := by
      rw [Finset.card_image_of_injOn hres_inj, hS_card]
    have hzero_not : (0 : residueField F) ∉ S_fin.image (IsLocalRing.residue (ringOfIntegers F)) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨ζ, hζ, h0⟩
      have hζn : ζ ^ n = 1 := by
        rcases Finset.mem_image.mp hζ with ⟨r, _, rfl⟩
        apply Subtype.ext
        apply F.val.injective
        have := (Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp r.2)
        simpa [mkRoot, Polynomial.IsRoot, sub_eq_zero] using this
      have hpow0 : (0 : residueField F) ^ n = 1 := by
        rw [← h0, ← map_pow, hζn, map_one]
      rw [zero_pow hn_pos.ne'] at hpow0
      exact zero_ne_one hpow0
    let : Fintype (residueField F) := Fintype.ofFinite _
    have hcard_ge : q ^ d ≤ Nat.card (residueField F) := by
      rw [Nat.card_eq_fintype_card, ← hn_add, ← himg_card]
      have hins : (insert (0 : residueField F) (S_fin.image (IsLocalRing.residue (ringOfIntegers F)))).card =
          (S_fin.image (IsLocalRing.residue (ringOfIntegers F))).card + 1 :=
        Finset.card_insert_of_notMem hzero_not
      rw [← hins]
      exact Finset.card_le_univ _
    rw [natCard_residueField_eq_pow hMF] at hcard_ge
    exact (Nat.pow_le_pow_iff_right hq_gt1).mp hcard_ge
  have hmem_S_fin : ∀ ζ : PadicAlgCl p, ζ ^ n = 1 →
      ∃ a ∈ S_fin, (a.1 : PadicAlgCl p) = ζ := by
    intro ζ hζ
    have hmem : ζ ∈ (Polynomial.X ^ n - 1 : Polynomial (PadicAlgCl p)).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot]
      simp [hζ]
    refine ⟨mkRoot ⟨ζ, hmem⟩, ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨ζ, hmem⟩, Finset.mem_attach _ _, rfl⟩
  have heq_one_of_fix_res : ∀ g : F ≃ₐ[M] F,
      (∀ a ∈ S_fin, redHom hMF g (IsLocalRing.residue (ringOfIntegers F) a) =
        IsLocalRing.residue (ringOfIntegers F) a) → g = 1 := by
    intro g hg_res
    have hfix_roots : ∀ ζ : PadicAlgCl p, ζ ^ n = 1 →
        ∀ hζF : ζ ∈ F, ((g ⟨ζ, hζF⟩ : F) : PadicAlgCl p) = ζ := by
      intro ζ hζ hζF
      obtain ⟨a, haS, ha_eq⟩ := hmem_S_fin ζ hζ
      have hga_pow : ((g a.1 : F) : PadicAlgCl p) ^ n = 1 := by
        have h1 : (g a.1) ^ n = 1 := by
          rw [← map_pow]
          have ha_pow : a.1 ^ n = 1 := by
            apply F.val.injective
            simpa [ha_eq] using hζ
          rw [ha_pow, map_one]
        simpa using congrArg F.val h1
      obtain ⟨b, hbS, hb_eq⟩ := hmem_S_fin ((g a.1 : F) : PadicAlgCl p) hga_pow
      have hbeq : b = redRingAut hMF g a := by
        apply Subtype.ext
        apply F.val.injective
        exact hb_eq
      have hres_eq : IsLocalRing.residue (ringOfIntegers F) b =
          IsLocalRing.residue (ringOfIntegers F) a := by
        rw [hbeq, ← redAlgEquiv_residue hMF g a]
        exact hg_res a haS
      have hba : b = a := hres_inj hbS haS hres_eq
      have hga_eq : ((g a.1 : F) : PadicAlgCl p) = ζ := by
        rw [← hb_eq, hba, ha_eq]
      have ha1 : a.1 = ⟨ζ, hζF⟩ := Subtype.ext ha_eq
      rwa [ha1] at hga_eq
    let Fix : IntermediateField ℚ_[p] (PadicAlgCl p) :=
      { carrier := {y : PadicAlgCl p | ∃ hy : y ∈ F, ((g ⟨y, hy⟩ : F) : PadicAlgCl p) = y}
        mul_mem' := by
          rintro x y ⟨hx, hgx⟩ ⟨hy, hgy⟩
          refine ⟨F.mul_mem hx hy, ?_⟩
          have : (⟨x * y, F.mul_mem hx hy⟩ : F) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
          change F.val (g ⟨x * y, F.mul_mem hx hy⟩) = x * y
          rw [this, map_mul, map_mul]
          exact congrArg₂ (· * ·) hgx hgy
        one_mem' := ⟨F.one_mem, by
          have : (⟨1, F.one_mem⟩ : F) = 1 := rfl
          rw [this, map_one]; rfl⟩
        add_mem' := by
          rintro x y ⟨hx, hgx⟩ ⟨hy, hgy⟩
          refine ⟨F.add_mem hx hy, ?_⟩
          have : (⟨x + y, F.add_mem hx hy⟩ : F) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
          change F.val (g ⟨x + y, F.add_mem hx hy⟩) = x + y
          rw [this, map_add, map_add]
          exact congrArg₂ (· + ·) hgx hgy
        zero_mem' := ⟨F.zero_mem, by
          have : (⟨0, F.zero_mem⟩ : F) = 0 := rfl
          rw [this, map_zero]; rfl⟩
        inv_mem' := by
          rintro x ⟨hx, hgx⟩
          refine ⟨F.inv_mem hx, ?_⟩
          have : (⟨x⁻¹, F.inv_mem hx⟩ : F) = (⟨x, hx⟩ : F)⁻¹ := rfl
          change F.val (g ⟨x⁻¹, F.inv_mem hx⟩) = x⁻¹
          rw [this, map_inv₀, map_inv₀]
          exact congrArg Inv.inv hgx
        algebraMap_mem' := fun r => by
          refine ⟨F.algebraMap_mem r, ?_⟩
          have hmemM : algebraMap ℚ_[p] (PadicAlgCl p) r ∈ M := M.algebraMap_mem r
          have hcomm := g.commutes ⟨algebraMap ℚ_[p] (PadicAlgCl p) r, hmemM⟩
          exact congrArg F.val hcomm }
    have hM_le_Fix : M ≤ Fix := by
      intro y hy
      refine ⟨hMF hy, ?_⟩
      exact congrArg F.val (g.commutes ⟨y, hy⟩)
    have hR_le_Fix : IntermediateField.adjoin ℚ_[p] (rootsSet (p := p) n) ≤ Fix := by
      rw [IntermediateField.adjoin_le_iff]
      intro ζ hζ
      have hle : IntermediateField.adjoin ℚ_[p] (rootsSet (p := p) n) ≤ F := le_sup_right
      exact ⟨hle (IntermediateField.subset_adjoin ℚ_[p] (rootsSet n) hζ),
        hfix_roots ζ hζ _⟩
    have hF_le_Fix : F ≤ Fix := sup_le hM_le_Fix hR_le_Fix
    ext x
    obtain ⟨hx, hgx⟩ := hF_le_Fix x.2
    exact hgx
  have hred_inj : Function.Injective (redHom hMF) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    refine heq_one_of_fix_res g (fun a _ => ?_)
    rw [hg]
    rfl
  have : Normal M F := Normal.tower_top_of_normal ℚ_[p] M F
  have : IsGalois M F := ⟨⟩
  have hext_le_d : extDeg hMF ≤ d := by
    let Fm : Subfield (residueField F) :=
      { carrier := {x : residueField F | x ^ (q ^ d) = x}
        mul_mem' := fun {a b} ha hb => by
          change a ^ (q ^ d) = a at ha
          change b ^ (q ^ d) = b at hb
          change (a * b) ^ (q ^ d) = a * b
          rw [mul_pow, ha, hb]
        one_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          let : Algebra (ZMod p) (residueField M) := ZMod.algebra (residueField M) p
          have : FiniteDimensional (ZMod p) (residueField M) := Module.Finite.of_finite
          have hq_pow : q = p ^ Module.finrank (ZMod p) (residueField M) := by
            simpa [q, ZMod.card] using Module.natCard_eq_pow_finrank (K := ZMod p) (V := residueField M)
          change a ^ (q ^ d) = a at ha
          change b ^ (q ^ d) = b at hb
          change (a + b) ^ (q ^ d) = a + b
          rw [hq_pow, ← pow_mul, add_pow_char_pow, pow_mul, ← hq_pow, ha, hb]
        zero_mem' := by simp [zero_pow (by omega : q ^ d ≠ 0)]
        neg_mem' := fun {a} ha => by
          change a ^ (q ^ d) = a at ha
          change (-a) ^ (q ^ d) = -a
          by_cases h2 : p = 2
          · subst h2
            have : -a = a := CharTwo.neg_eq a
            rw [this, ha]
          · have hodd : Odd (q ^ d) := by
              let : Algebra (ZMod p) (residueField M) := ZMod.algebra (residueField M) p
              have : FiniteDimensional (ZMod p) (residueField M) := Module.Finite.of_finite
              have hq_pow : q = p ^ Module.finrank (ZMod p) (residueField M) := by
                simpa [q, ZMod.card] using Module.natCard_eq_pow_finrank (K := ZMod p) (V := residueField M)
              rw [hq_pow, ← pow_mul]
              exact ((Fact.out : Nat.Prime p).odd_of_ne_two h2).pow
            rw [hodd.neg_pow, ha]
        inv_mem' := fun {a} ha => by
          change a ^ (q ^ d) = a at ha
          change (a⁻¹) ^ (q ^ d) = a⁻¹
          rw [inv_pow, ha] }
    have hFm_card : Nat.card Fm ≤ q ^ d := by
      let P : Polynomial (residueField F) := Polynomial.X ^ (q ^ d) - Polynomial.X
      have hPne : P ≠ 0 := by
        intro h0
        have := congrArg (fun Q : Polynomial (residueField F) => Q.coeff (q ^ d)) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_X,
          Polynomial.coeff_zero, if_neg (by omega : 1 ≠ q ^ d), sub_zero] at this
        exact one_ne_zero this
      have hsub : (Fm : Set (residueField F)) ⊆ (P.roots.toFinset : Set (residueField F)) := by
        intro x hx
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        exact hx
      let : Fintype Fm := Fintype.ofFinite _
      calc Nat.card Fm
          = Fintype.card Fm := Nat.card_eq_fintype_card
        _ ≤ P.roots.toFinset.card := by
            let emb : Fm → P.roots.toFinset := fun x => ⟨x.1, hsub x.2⟩
            have hemb : Function.Injective emb := fun a b hab =>
              Subtype.ext (congrArg (fun x : P.roots.toFinset => (x : residueField F)) hab)
            have hle : Fintype.card Fm ≤ Fintype.card P.roots.toFinset :=
              Fintype.card_le_of_injective emb hemb
            simpa [Fintype.card_coe] using hle
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ q ^ d := by
            dsimp [P]
            exact le_trans (Polynomial.natDegree_sub_le _ _)
              (max_le (by simp) (by simp; omega))
    have hM_sub_Fm : ∀ a : residueField M, incResidueField hMF a ∈ Fm := by
      intro a
      change (incResidueField hMF a) ^ (q ^ d) = incResidueField hMF a
      rw [← map_pow]
      congr 1
      have haq : ∀ k : ℕ, a ^ (q ^ k) = a := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_mul, ih]
          let : Fintype (residueField M) := Fintype.ofFinite _
          simpa [q, Nat.card_eq_fintype_card] using FiniteField.pow_card a
      exact haq d
    let incFm : residueField M →+* Fm := (incResidueField hMF).codRestrict Fm hM_sub_Fm
    let : Algebra (residueField M) Fm := incFm.toAlgebra
    have : Finite Fm := Subtype.finite
    have : FiniteDimensional (residueField M) Fm := Module.Finite.of_finite
    have hfin_Fm : Module.finrank (residueField M) Fm ≤ d := by
      have hpow := Module.natCard_eq_pow_finrank (K := residueField M) (V := Fm)
      rw [hpow] at hFm_card
      exact (Nat.pow_le_pow_iff_right hq_gt1).mp hFm_card
    let restr : (F ≃ₐ[M] F) → (Fm ≃ₐ[residueField M] Fm) := fun g =>
      { toFun := fun x => ⟨redHom hMF g x.1, by
          change (redHom hMF g x.1) ^ (q ^ d) = redHom hMF g x.1
          rw [← map_pow, x.2]⟩
        invFun := fun x => ⟨(redHom hMF g).symm x.1, by
          change ((redHom hMF g).symm x.1) ^ (q ^ d) = (redHom hMF g).symm x.1
          rw [← map_pow, x.2]⟩
        left_inv := fun x => Subtype.ext ((redHom hMF g).symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext ((redHom hMF g).apply_symm_apply x.1)
        map_mul' := fun a b => Subtype.ext (map_mul (redHom hMF g) a.1 b.1)
        map_add' := fun a b => Subtype.ext (map_add (redHom hMF g) a.1 b.1)
        commutes' := fun r => Subtype.ext ((redHom hMF g).commutes r) }
    have hS_in_Fm : ∀ a ∈ S_fin, IsLocalRing.residue (ringOfIntegers F) a ∈ Fm := by
      intro a ha
      change (IsLocalRing.residue (ringOfIntegers F) a) ^ (q ^ d) =
        IsLocalRing.residue (ringOfIntegers F) a
      have han : a ^ n = 1 := by
        rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
        apply Subtype.ext
        apply F.val.injective
        have := (Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp r.2)
        simpa [mkRoot, Polynomial.IsRoot, sub_eq_zero] using this
      rw [← hn_add, pow_succ, ← map_pow, han, map_one, one_mul]
    have hrestr_inj : Function.Injective restr := by
      intro g₁ g₂ h12
      have h1 : g₁⁻¹ * g₂ = 1 := by
        refine heq_one_of_fix_res (g₁⁻¹ * g₂) (fun a ha => ?_)
        have hmem := hS_in_Fm a ha
        have hval := congrArg (fun e : Fm ≃ₐ[residueField M] Fm => (e ⟨_, hmem⟩).1) h12
        dsimp [restr] at hval
        rw [map_mul, map_inv, AlgEquiv.mul_apply]
        exact (redHom hMF g₁).symm_apply_eq.mpr hval.symm
      exact eq_of_inv_mul_eq_one h1
    have hcard_le : Nat.card (F ≃ₐ[M] F) ≤ Nat.card (Fm ≃ₐ[residueField M] Fm) :=
      Nat.card_le_card_of_injective restr hrestr_inj
    have hcard_aut_F : Nat.card (F ≃ₐ[M] F) = extDeg hMF := IsGalois.card_aut_eq_finrank M F
    have hcard_aut_Fm : Nat.card (Fm ≃ₐ[residueField M] Fm) ≤ Module.finrank (residueField M) Fm := by
      let f : (Fm ≃ₐ[residueField M] Fm) → (Fm →ₐ[residueField M] Fm) := fun e => e.toAlgHom
      have hfinj : Function.Injective f := fun a b hab => AlgEquiv.ext (fun x => congrArg (fun h => h x) hab)
      exact le_trans (Nat.card_le_card_of_injective f hfinj) (card_algHom_le_finrank _ _ _)
    omega
  have hf_le_ext : inertiaDeg hMF ≤ extDeg hMF := inertiaDeg_le_extDeg hMF
  exact ⟨hfinF, hnormF, by omega, by omega, hred_inj⟩

private lemma finrank_map_val {E F : IntermediateField ℚ_[p] (PadicAlgCl p)} (hEF : E ≤ F)
    (Ksub : let : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
      IntermediateField E F) :
    let : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let K : IntermediateField ℚ_[p] (PadicAlgCl p) := (Ksub.restrictScalars ℚ_[p]).map F.val
    have hKF : K ≤ F := by rintro y ⟨x, _, rfl⟩; exact x.2
    extDeg hKF = Module.finrank Ksub F := by
  let : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  let K : IntermediateField ℚ_[p] (PadicAlgCl p) := (Ksub.restrictScalars ℚ_[p]).map F.val
  have hKF : K ≤ F := by rintro y ⟨x, _, rfl⟩; exact x.2
  let : Algebra K F := (IntermediateField.inclusion hKF).toRingHom.toAlgebra
  let eK : Ksub ≃+* K :=
    { toFun := fun x => ⟨(x.1 : PadicAlgCl p), ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨⟨y.1, hKF y.2⟩, by
        rcases y.2 with ⟨x, hx, hxy⟩
        have : (⟨y.1, hKF y.2⟩ : F) = x := Subtype.ext hxy.symm
        exact this ▸ hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact (Algebra.finrank_eq_of_equiv_equiv eK (RingEquiv.refl F)
    (RingHom.ext fun _ => Subtype.ext rfl)).symm

private lemma inertiaDeg_eq_of_aut
    {E K F : IntermediateField ℚ_[p] (PadicAlgCl p)} (hEK : E ≤ K) (hKF : K ≤ F)
    [FiniteDimensional ℚ_[p] F]
    (τ : let : Algebra E F := (IntermediateField.inclusion (hEK.trans hKF)).toRingHom.toAlgebra
      F ≃ₐ[E] F)
    (τ_K : let : Algebra K F := (IntermediateField.inclusion hKF).toRingHom.toAlgebra
      F ≃ₐ[K] F)
    (hτ_eq : ∀ x : F, τ_K x = τ x)
    (hord : orderOf (redHom (hEK.trans hKF) τ) = extDeg hKF) :
    inertiaDeg hKF = extDeg hKF := by
  have hEF : E ≤ F := hEK.trans hKF
  have : FiniteDimensional ℚ_[p] K :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hKF).toLinearMap
      (IntermediateField.inclusion hKF).injective
  have : Finite (residueField K) := finite_residueField K
  have : Finite (residueField F) := finite_residueField F
  let : Algebra (residueField K) (residueField F) := (incResidueField hKF).toAlgebra
  let : Module (residueField K) (residueField F) := (incResidueField hKF).toAlgebra.toModule
  have : FiniteDimensional (residueField K) (residueField F) := Module.Finite.of_finite
  let : Algebra (residueField E) (residueField F) := (incResidueField hEF).toAlgebra
  have hred_eq : ∀ y : residueField F, redHom hKF τ_K y = redHom hEF τ y := by
    intro y
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    change redAlgEquiv hKF τ_K (IsLocalRing.residue _ a) =
      redAlgEquiv hEF τ (IsLocalRing.residue _ a)
    rw [redAlgEquiv_residue, redAlgEquiv_residue]
    congr 1
    apply Subtype.ext
    exact hτ_eq a.1
  have hpow_eq : ∀ (k : ℕ) (y : residueField F),
      ((redHom hKF τ_K) ^ k) y = ((redHom hEF τ) ^ k) y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hred_eq]
  have hord_K : orderOf (redHom hKF τ_K) = extDeg hKF := by
    rw [← hord]
    have heq_pow : ∀ k : ℕ, ((redHom hKF τ_K) ^ k = 1) ↔ ((redHom hEF τ) ^ k = 1) := by
      intro k
      constructor
      · intro hk
        apply AlgEquiv.ext
        intro y
        rw [← hpow_eq k y, hk]
        rfl
      · intro hk
        apply AlgEquiv.ext
        intro y
        rw [hpow_eq k y, hk]
        rfl
    refine Nat.dvd_antisymm ?_ ?_
    · exact orderOf_dvd_of_pow_eq_one ((heq_pow _).mpr (pow_orderOf_eq_one _))
    · exact orderOf_dvd_of_pow_eq_one ((heq_pow _).mp (pow_orderOf_eq_one _))
  have hm_le_card : extDeg hKF ≤ Nat.card (residueField F ≃ₐ[residueField K] residueField F) := by
    rw [← hord_K, ← Nat.card_zpowers]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hcard_le_f : Nat.card (residueField F ≃ₐ[residueField K] residueField F) ≤ inertiaDeg hKF := by
    let f_emb : (residueField F ≃ₐ[residueField K] residueField F) →
        (residueField F →ₐ[residueField K] residueField F) := fun e => e.toAlgHom
    have hinj : Function.Injective f_emb :=
      fun a b hab => AlgEquiv.ext (fun x => congrArg (fun h => h x) hab)
    exact le_trans (Nat.card_le_card_of_injective f_emb hinj) (card_algHom_le_finrank _ _ _)
  have hf_le_ext : inertiaDeg hKF ≤ extDeg hKF := inertiaDeg_le_extDeg hKF
  omega

private lemma conjunct2 (E L : IntermediateField ℚ_[p] (PadicAlgCl p))
    (hEL : E ≤ L) [FiniteDimensional ℚ_[p] L] :
    ∃ F : IntermediateField ℚ_[p] (PadicAlgCl p),
      FiniteDimensional ℚ_[p] F ∧ L ≤ F ∧ IsGood E F := by
  let M : IntermediateField ℚ_[p] (PadicAlgCl p) := IntermediateField.normalClosure ℚ_[p] L (PadicAlgCl p)
  have hLM : L ≤ M := IntermediateField.le_normalClosure L
  have hEM : E ≤ M := hEL.trans hLM
  have : FiniteDimensional ℚ_[p] M := normalClosure.is_finiteDimensional ℚ_[p] L (PadicAlgCl p)
  have : Normal ℚ_[p] M := normalClosure.normal ℚ_[p] L (PadicAlgCl p)
  have : FiniteDimensional ℚ_[p] E :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hEM).toLinearMap
      (IntermediateField.inclusion hEM).injective
  let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] E M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FiniteDimensional E M := FiniteDimensional.right ℚ_[p] E M
  have : Normal E M := Normal.tower_top_of_normal ℚ_[p] E M
  have hgal_EM : IsGalois E M := ⟨⟩
  have : Finite (residueField E) := finite_residueField E
  have : Finite (residueField M) := finite_residueField M
  let : Fintype (residueField E) := Fintype.ofFinite _
  let : Algebra (residueField E) (residueField M) := (incResidueField hEM).toAlgebra
  let : Module (residueField E) (residueField M) := (incResidueField hEM).toAlgebra.toModule
  have : FiniteDimensional (residueField E) (residueField M) := Module.Finite.of_finite
  have : Algebra.IsAlgebraic (residueField E) (residueField M) :=
    Algebra.IsAlgebraic.of_finite _ _
  let frobM : residueField M ≃ₐ[residueField E] residueField M :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (residueField E) (residueField M)
  have hord_frobM : orderOf frobM = inertiaDeg hEM :=
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (residueField E) (residueField M)
  obtain ⟨σ, hσ⟩ := surjective_redHom hEM hgal_EM frobM
  set m : ℕ := orderOf σ
  have hm_pos : 0 < m := orderOf_pos σ
  set f : ℕ := inertiaDeg hEM
  have hf_pos : 0 < f := inertiaDeg_pos hEM
  have hf_dvd_m : f ∣ m := by
    rw [← hord_frobM]
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [← hσ, ← map_pow, pow_orderOf_eq_one, map_one]
  set d : ℕ := m / f
  have hfd : f * d = m := Nat.mul_div_cancel' hf_dvd_m
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hd0, mul_zero] at hfd
    omega
  set qM : ℕ := Nat.card (residueField M)
  let F : IntermediateField ℚ_[p] (PadicAlgCl p) := adjoinRoots M (qM ^ d - 1)
  have hMF : M ≤ F := le_sup_left
  have hEF : E ≤ F := hEM.trans hMF
  have hLF : L ≤ F := hLM.trans hMF
  let : Algebra M F := (IntermediateField.inclusion hMF).toRingHom.toAlgebra
  let : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] M F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower ℚ_[p] E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower E M F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨hfinF, hnormF, hfin_MF, hext_MF, hred_MF_inj⟩ := adjoinRoots_unramified M hd_pos
  have : FiniteDimensional ℚ_[p] F := hfinF
  have : Normal ℚ_[p] F := hnormF
  have : FiniteDimensional E F := FiniteDimensional.right ℚ_[p] E F
  have : FiniteDimensional M F := FiniteDimensional.right ℚ_[p] M F
  have : Normal E F := Normal.tower_top_of_normal ℚ_[p] E F
  have : Normal M F := Normal.tower_top_of_normal ℚ_[p] M F
  have hgal_EF : IsGalois E F := ⟨⟩
  have hgal_MF : IsGalois M F := ⟨⟩
  have : Finite (residueField F) := finite_residueField F
  let : Algebra (residueField E) (residueField F) := (incResidueField hEF).toAlgebra
  let : Algebra (residueField M) (residueField F) := (incResidueField hMF).toAlgebra
  let : Module (residueField E) (residueField F) := (incResidueField hEF).toAlgebra.toModule
  let : Module (residueField M) (residueField F) := (incResidueField hMF).toAlgebra.toModule
  have : IsScalarTower (residueField E) (residueField M) (residueField F) := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    change incResidueField hEF (IsLocalRing.residue _ a) =
      incResidueField hMF (incResidueField hEM (IsLocalRing.residue _ a))
    simp only [incResidueField, IsLocalRing.ResidueField.map_residue]
    rfl
  have : FiniteDimensional (residueField E) (residueField F) := Module.Finite.of_finite
  have : Algebra.IsAlgebraic (residueField E) (residueField F) :=
    Algebra.IsAlgebraic.of_finite _ _
  have hfin_EF : inertiaDeg hEF = m := by
    rw [inertiaDeg_tower hEM hMF, hfin_MF, hfd]
  let frobF : residueField F ≃ₐ[residueField E] residueField F :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (residueField E) (residueField F)
  have hord_frobF : orderOf frobF = m :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (residueField E) (residueField F)).trans hfin_EF
  let σ_tilde : F ≃ₐ[E] F := σ.liftNormal F
  have hσ_tilde_M : ∀ x : M, σ_tilde (IntermediateField.inclusion hMF x) =
      IntermediateField.inclusion hMF (σ x) :=
    fun x => AlgEquiv.liftNormal_commutes σ F x
  have hred_σ_tilde_M : ∀ x : residueField M,
      redHom hEF σ_tilde (incResidueField hMF x) = incResidueField hMF (frobM x) := by
    intro x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    rw [← hσ]
    change redAlgEquiv hEF σ_tilde (IsLocalRing.residue (ringOfIntegers F) (incRingOfIntegers hMF a)) =
      incResidueField hMF (redAlgEquiv hEM σ (IsLocalRing.residue (ringOfIntegers M) a))
    rw [redAlgEquiv_residue, redAlgEquiv_residue]
    simp only [incResidueField, IsLocalRing.ResidueField.map_residue]
    congr 1
    apply Subtype.ext
    exact hσ_tilde_M a.1
  let ψ_res : residueField F ≃ₐ[residueField M] residueField F :=
    AlgEquiv.ofRingEquiv (f := ((redHom hEF σ_tilde)⁻¹ * frobF).toRingEquiv) (by
      intro x
      change ((redHom hEF σ_tilde)⁻¹ * frobF) (incResidueField hMF x) = incResidueField hMF x
      rw [AlgEquiv.mul_apply]
      have hfrob_eq : frobF (incResidueField hMF x) = incResidueField hMF (frobM x) := by
        change (incResidueField hMF x) ^ Fintype.card (residueField E) =
          incResidueField hMF (x ^ Fintype.card (residueField E))
        rw [map_pow]
      rw [hfrob_eq, ← hred_σ_tilde_M x]
      exact (redHom hEF σ_tilde).symm_apply_apply _)
  obtain ⟨h, hh⟩ := surjective_redHom hMF hgal_MF ψ_res
  let hE : F ≃ₐ[E] F := h.restrictScalars E
  let τ : F ≃ₐ[E] F := σ_tilde * hE
  have hτ_M : ∀ x : M, τ (IntermediateField.inclusion hMF x) =
      IntermediateField.inclusion hMF (σ x) := by
    intro x
    change σ_tilde (h (IntermediateField.inclusion hMF x)) = IntermediateField.inclusion hMF (σ x)
    have hcomm : h (IntermediateField.inclusion hMF x) = IntermediateField.inclusion hMF x :=
      h.commutes x
    rw [hcomm, hσ_tilde_M x]
  have hτ_pow_M : ∀ (k : ℕ) (x : M), (τ ^ k) (IntermediateField.inclusion hMF x) =
      IntermediateField.inclusion hMF ((σ ^ k) x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
      exact hτ_M ((σ ^ k) x)
  have hred_τ : redHom hEF τ = frobF := by
    ext y
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    have hred_hE : redHom hEF hE (IsLocalRing.residue (ringOfIntegers F) a) =
        redHom hMF h (IsLocalRing.residue (ringOfIntegers F) a) := by
      change redAlgEquiv hEF hE (IsLocalRing.residue _ a) = redAlgEquiv hMF h (IsLocalRing.residue _ a)
      rw [redAlgEquiv_residue, redAlgEquiv_residue]
      rfl
    rw [map_mul, AlgEquiv.mul_apply, hred_hE, hh]
    change redHom hEF σ_tilde (((redHom hEF σ_tilde)⁻¹ * frobF) (IsLocalRing.residue _ a)) = _
    rw [AlgEquiv.mul_apply]
    exact (redHom hEF σ_tilde).apply_symm_apply _
  have hτ_pow_m : τ ^ m = 1 := by
    let τm_M : F ≃ₐ[M] F :=
      AlgEquiv.ofRingEquiv (f := (τ ^ m).toRingEquiv) (fun x => by
        change (τ ^ m) (IntermediateField.inclusion hMF x) = IntermediateField.inclusion hMF x
        rw [hτ_pow_M m x, pow_orderOf_eq_one, AlgEquiv.one_apply])
    have hred_τm : redHom hMF τm_M = 1 := by
      ext y
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
      have h1 : redHom hMF τm_M (IsLocalRing.residue (ringOfIntegers F) a) =
          redHom hEF (τ ^ m) (IsLocalRing.residue (ringOfIntegers F) a) := by
        change redAlgEquiv hMF τm_M (IsLocalRing.residue _ a) =
          redAlgEquiv hEF (τ ^ m) (IsLocalRing.residue _ a)
        rw [redAlgEquiv_residue, redAlgEquiv_residue]
        rfl
      rw [h1, map_pow, hred_τ, ← hord_frobF, pow_orderOf_eq_one]
      rfl
    have hτm_eq1 : τm_M = 1 := hred_MF_inj (hred_τm.trans (map_one _).symm)
    exact AlgEquiv.ext fun x => congrArg (fun e : F ≃ₐ[M] F => e x) hτm_eq1
  have hord_τ : orderOf τ = m := by
    have hdvd1 : orderOf τ ∣ m := orderOf_dvd_of_pow_eq_one hτ_pow_m
    have hdvd2 : m ∣ orderOf τ := by
      refine orderOf_dvd_of_pow_eq_one ?_
      apply AlgEquiv.ext
      intro x
      apply (IntermediateField.inclusion hMF).injective
      change IntermediateField.inclusion hMF ((σ ^ orderOf τ) x) =
        IntermediateField.inclusion hMF ((1 : M ≃ₐ[E] M) x)
      rw [← hτ_pow_M (orderOf τ) x, pow_orderOf_eq_one, AlgEquiv.one_apply, AlgEquiv.one_apply]
    exact Nat.dvd_antisymm hdvd1 hdvd2
  let H : Subgroup (F ≃ₐ[E] F) := Subgroup.zpowers τ
  let Ksub : IntermediateField E F := IntermediateField.fixedField H
  let K : IntermediateField ℚ_[p] (PadicAlgCl p) := (Ksub.restrictScalars ℚ_[p]).map F.val
  have hEK : E ≤ K := by
    intro y hy
    refine ⟨IntermediateField.inclusion hEF ⟨y, hy⟩, ?_, rfl⟩
    intro g
    exact g.1.commutes ⟨y, hy⟩
  have hKF : K ≤ F := by
    rintro y ⟨x, _, rfl⟩
    exact x.2
  have hfinK : FiniteDimensional ℚ_[p] K :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hKF).toLinearMap
      (IntermediateField.inclusion hKF).injective
  have hext_KF : extDeg hKF = m := by
    have hfr : extDeg hKF = Module.finrank Ksub F := finrank_map_val hEF Ksub
    have hcard_H : Nat.card H = m := by
      rw [Nat.card_zpowers, hord_τ]
    have hff : Module.finrank Ksub F = Nat.card H :=
      IntermediateField.finrank_fixedField_eq_card H
    exact hfr.trans (hff.trans hcard_H)
  have hfin_KF : inertiaDeg hKF = m := by
    let : Algebra K F := (IntermediateField.inclusion hKF).toRingHom.toAlgebra
    let τ_K : F ≃ₐ[K] F :=
      AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun x => by
        rcases x.2 with ⟨y, hy, hyx⟩
        have hxy : IntermediateField.inclusion hKF x = y := Subtype.ext hyx.symm
        change τ (IntermediateField.inclusion hKF x) = IntermediateField.inclusion hKF x
        rw [hxy]
        exact hy ⟨τ, Subgroup.mem_zpowers τ⟩)
    have h1 := inertiaDeg_eq_of_aut hEK hKF τ τ_K (fun _ => rfl)
      (by rw [hred_τ, hord_frobF, hext_KF])
    exact h1.trans hext_KF
  have hfin_EK : inertiaDeg hEK = 1 := by
    have htw := inertiaDeg_tower hEK hKF
    have heq : hEK.trans hKF = hEF := rfl
    rw [heq, hfin_EF, hfin_KF] at htw
    exact Nat.eq_of_mul_eq_mul_right hm_pos (by simpa using htw.symm)
  have htot : IsTotallyRamified hEK := isTotallyRamified_of_inertiaDeg_eq_one hEK hfin_EK
  have hunram : IsUnramified hKF := isUnramified_of_inertiaDeg_eq_extDeg hKF (hfin_KF.trans hext_KF.symm)
  exact ⟨F, hfinF, hLF, K, hEK, hKF, htot, hunram⟩

end LocalFieldTheory

end OMA.S_mo_458265_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_458265_c2.main := by
  refine ⟨OMA.S_mo_458265_c2_Proof.conjunct1, ?_⟩
  intro p _ E L hEL hfinL
  exact OMA.S_mo_458265_c2_Proof.conjunct2 E L hEL
