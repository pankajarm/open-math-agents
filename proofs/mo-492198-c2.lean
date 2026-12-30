import OMAStatements.S_mo_492198_c2

namespace Mo492198C2Proof

open NumberField Polynomial

section Bridge

variable (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

omit [NumberField K] in
private lemma realUnits_eq_range [IsTotallyReal K] [IsTotallyComplex L]
    [Algebra.IsQuadraticExtension K L] :
    (Units.map (algebraMap (RingOfIntegers K) (RingOfIntegers L)).toMonoidHom).range =
      IsCMField.realUnits L := by
  let e : K ≃+* maximalRealSubfield L := CMExtension.equivMaximalRealSubfield K L
  let eO : RingOfIntegers K ≃+* RingOfIntegers (maximalRealSubfield L) :=
    RingOfIntegers.mapRingEquiv e
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨Units.map eO.toMonoidHom v, ?_⟩
    apply Units.coe_injective L
    change algebraMap (maximalRealSubfield L) L (e (v : K)) = algebraMap K L (v : K)
    exact CMExtension.equivMaximalRealSubfield_apply K L (v : K)
  · rintro ⟨v, rfl⟩
    refine ⟨Units.map eO.symm.toMonoidHom v, ?_⟩
    apply Units.coe_injective L
    change algebraMap K L (e.symm (v : maximalRealSubfield L)) =
      algebraMap (maximalRealSubfield L) L (v : maximalRealSubfield L)
    exact CMExtension.algebraMap_equivMaximalRealSubfield_symm_apply K L
      (v : maximalRealSubfield L)

private lemma muTimesUnits_eq_realUnits_sup_torsion [IsTotallyReal K] [IsTotallyComplex L]
    [Algebra.IsQuadraticExtension K L] :
    OMA.S_mo_492198_c2.muTimesUnits K L =
      IsCMField.realUnits L ⊔ Units.torsion L := by
  unfold OMA.S_mo_492198_c2.muTimesUnits Units.torsion
  rw [realUnits_eq_range K L, sup_comm]

private lemma index_muTimesUnits_eq_indexRealUnits [IsTotallyReal K] [IsTotallyComplex L]
    [Algebra.IsQuadraticExtension K L] :
    have : IsCMField L := IsCMField.ofCMExtension K L
    (OMA.S_mo_492198_c2.muTimesUnits K L).index = IsCMField.indexRealUnits L := by
  have : IsCMField L := IsCMField.ofCMExtension K L
  rw [muTimesUnits_eq_realUnits_sup_torsion K L, IsCMField.indexRealUnits]

end Bridge

section Part1

private lemma torsion_eq_one_or_neg_one_of_totallyReal (K : Type) [Field K] [NumberField K]
    [IsTotallyReal K] (ζ : Units.torsion K) :
    (ζ : (RingOfIntegers K)ˣ) = 1 ∨ (ζ : (RingOfIntegers K)ˣ) = -1 := by
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  have hreal : ComplexEmbedding.IsReal φ := IsTotallyReal.complexEmbedding_isReal φ
  have hconj : starRingEnd ℂ (φ (ζ.1 : K)) = φ (ζ.1 : K) := by
    have h1 := RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hreal) (ζ.1 : K)
    simpa [ComplexEmbedding.conjugate_coe_eq] using h1
  have him : (φ (ζ.1 : K)).im = 0 := Complex.conj_eq_iff_im.mp hconj
  have hnorm : ‖φ (ζ.1 : K)‖ = 1 := (Units.mem_torsion K).mp ζ.2 (InfinitePlace.mk φ)
  have habs : |(φ (ζ.1 : K)).re| = 1 := by
    let r : ℝ := (φ (ζ.1 : K)).re
    have hre : φ (ζ.1 : K) = (r : ℂ) := by
      apply Complex.ext
      · simp [r]
      · simp [him]
    rw [hre, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp habs with hpos | hneg
  · left
    apply Units.coe_injective K
    apply φ.injective
    apply Complex.ext <;> simp [hpos, him]
  · right
    apply Units.coe_injective K
    apply φ.injective
    apply Complex.ext <;> simp [hneg, him]

private lemma norm_zpow_unit {K : Type} [Field K] [NumberField K]
    (x : (RingOfIntegers K)ˣ) (m : ℤ) :
    Algebra.norm ℚ ((x ^ m : (RingOfIntegers K)ˣ) : K) = (Algebra.norm ℚ (x : K)) ^ m := by
  have hcoe : ((x ^ m : (RingOfIntegers K)ˣ) : K) = (x : K) ^ m := Units.coe_zpow x m
  rw [hcoe]
  cases m with
  | ofNat n =>
    simp [map_pow]
  | negSucc n =>
    simp only [zpow_negSucc]
    have hinv : Algebra.norm ℚ (((x : K) ^ (n + 1))⁻¹) =
        (Algebra.norm ℚ ((x : K) ^ (n + 1)))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (Units.coe_ne_zero x)), map_one]
    rw [hinv, map_pow]

private lemma part1 :
    ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L],
      IsTotallyReal K → IsTotallyComplex L →
      Module.finrank ℚ K = 2 → Module.finrank K L = 2 →
      (∃ u : (RingOfIntegers K)ˣ, Algebra.norm ℚ ((u : RingOfIntegers K) : K) = -1) →
      (OMA.S_mo_492198_c2.muTimesUnits K L).index = 1 := by
  intro K L _ _ _ _ _ hK hL hdegK hdegL hu0
  have : IsTotallyReal K := hK
  have : IsTotallyComplex L := hL
  have : Algebra.IsQuadraticExtension K L := ⟨hdegL⟩
  have : IsCMField L := IsCMField.ofCMExtension K L
  obtain ⟨u0, hu0_norm⟩ := hu0
  have hrank : Units.rank K = 1 := by
    rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank, hdegK]
  let ε : (RingOfIntegers K)ˣ := Units.fundSystem K ⟨0, by omega⟩
  have hdir : ∀ x : (RingOfIntegers K)ˣ,
      ∃ (ζ : (RingOfIntegers K)ˣ) (m : ℤ), (ζ = 1 ∨ ζ = -1) ∧ x = ζ * ε ^ m := by
    intro x
    obtain ⟨⟨ζ, f⟩, hx, _⟩ := Units.exist_unique_eq_mul_prod K x
    have hprod : (∏ i : Fin (Units.rank K), Units.fundSystem K i ^ f i) =
        ε ^ f ⟨0, by omega⟩ := by
      have huniv : (Finset.univ : Finset (Fin (Units.rank K))) = {⟨0, by omega⟩} := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext
        have hi := i.isLt
        omega
      rw [huniv, Finset.prod_singleton]
    refine ⟨ζ.1, f ⟨0, by omega⟩, torsion_eq_one_or_neg_one_of_totallyReal K ζ, ?_⟩
    simpa [hprod] using hx
  have hnorm_neg_one : Algebra.norm ℚ ((-1 : (RingOfIntegers K)ˣ) : K) = 1 := by
    change Algebra.norm ℚ (-1 : K) = 1
    have h1 : (-1 : K) = algebraMap ℚ K (-1) := by simp
    rw [h1, Algebra.norm_algebraMap, hdegK]
    norm_num
  have hnorm_sign : ∀ ζ : (RingOfIntegers K)ˣ, (ζ = 1 ∨ ζ = -1) →
      Algebra.norm ℚ (ζ : K) = 1 := by
    rintro ζ (rfl | rfl)
    · rw [Units.coe_one, map_one]
    · exact hnorm_neg_one
  have hε_norm : Algebra.norm ℚ (ε : K) = -1 := by
    obtain ⟨ζ0, m0, hζ0, hu0_eq⟩ := hdir u0
    have h1 : Algebra.norm ℚ (u0 : K) = (Algebra.norm ℚ (ε : K)) ^ m0 := by
      rw [hu0_eq, Units.coe_mul, map_mul, hnorm_sign ζ0 hζ0, one_mul, norm_zpow_unit]
    have habs : |Algebra.norm ℚ (ε : K)| = 1 := Units.norm K ε
    rcases abs_eq (by positivity : (0 : ℚ) ≤ 1) |>.mp habs with hpos | hneg
    · exfalso
      rw [hpos, one_zpow] at h1
      change Algebra.norm ℚ (u0 : K) = -1 at hu0_norm
      linarith
    · exact hneg
  apply Subgroup.index_eq_one.mpr
  rw [Subgroup.eq_top_iff']
  intro w
  let x : (RingOfIntegers L)ˣ := w * IsCMField.unitsComplexConj L w
  have hx_fix : IsCMField.unitsComplexConj L x = x := by
    apply Units.coe_injective L
    simp only [x, map_mul, Units.coe_mul]
    have hinv : (IsCMField.unitsComplexConj L (IsCMField.unitsComplexConj L w) : L) = (w : L) := by
      change IsCMField.complexConj L (IsCMField.complexConj L (w : L)) = (w : L)
      exact IsCMField.complexConj_apply_apply L (w : L)
    rw [hinv, mul_comm]
  have hx_real : x ∈ IsCMField.realUnits L :=
    (IsCMField.unitsComplexConj_eq_self_iff L x).mp hx_fix
  rw [← realUnits_eq_range K L] at hx_real
  obtain ⟨v, hv_eq⟩ := hx_real
  have hv_coe : algebraMap K L (v : K) = (w : L) * IsCMField.complexConj L (w : L) :=
    congr_arg (fun u : (RingOfIntegers L)ˣ => (u : L)) hv_eq
  have hv_pos : ∀ φ : K →+* ℂ, ∃ r : ℝ, 0 < r ∧ φ (v : K) = (r : ℂ) := by
    intro φ
    let ψ : L →+* ℂ := ComplexEmbedding.lift L φ
    have hψ : ψ (algebraMap K L (v : K)) = φ (v : K) :=
      ComplexEmbedding.lift_algebraMap_apply L φ (v : K)
    refine ⟨Complex.normSq (ψ (w : L)), ?_, ?_⟩
    · exact Complex.normSq_pos.mpr (map_ne_zero_iff ψ ψ.injective |>.mpr (Units.coe_ne_zero w))
    · rw [← hψ, hv_coe, map_mul, IsCMField.complexEmbedding_complexConj L ψ, Complex.mul_conj]
  have hv_norm : Algebra.norm ℚ (v : K) = 1 := by
    have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ (v : K)
    have hr : ∀ σ : K →ₐ[ℚ] ℂ, ∃ r : ℝ, 0 < r ∧ σ (v : K) = (r : ℂ) :=
      fun σ => hv_pos σ.toRingHom
    choose r hr_pos hr_eq using hr
    have hre : (Algebra.norm ℚ (v : K) : ℝ) = ∏ σ : K →ₐ[ℚ] ℂ, r σ := by
      have hC : ((Algebra.norm ℚ (v : K) : ℝ) : ℂ) = ((∏ σ : K →ₐ[ℚ] ℂ, r σ : ℝ) : ℂ) := by
        calc
          ((Algebra.norm ℚ (v : K) : ℝ) : ℂ) = algebraMap ℚ ℂ (Algebra.norm ℚ (v : K)) := by simp
          _ = ∏ σ : K →ₐ[ℚ] ℂ, σ (v : K) := hprod
          _ = ∏ σ : K →ₐ[ℚ] ℂ, (r σ : ℂ) := Finset.prod_congr rfl fun σ _ => hr_eq σ
          _ = ((∏ σ : K →ₐ[ℚ] ℂ, r σ : ℝ) : ℂ) := by push_cast; rfl
      exact Complex.ofReal_injective hC
    have hpos_R : (0 : ℝ) < (Algebra.norm ℚ (v : K) : ℝ) := by
      rw [hre]
      exact Finset.prod_pos fun σ _ => hr_pos σ
    have hpos_Q : (0 : ℚ) < Algebra.norm ℚ (v : K) := by exact_mod_cast hpos_R
    have habs : |Algebra.norm ℚ (v : K)| = 1 := Units.norm K v
    rw [abs_of_pos hpos_Q] at habs
    exact habs
  obtain ⟨ζ, m, hζ, hv_dir⟩ := hdir v
  have hm_even : Even m := by
    by_contra hnot
    have hodd : Odd m := Int.not_even_iff_odd.mp hnot
    obtain ⟨t, rfl⟩ := hodd
    have h1 : Algebra.norm ℚ (v : K) = (-1 : ℚ) ^ (2 * t + 1) := by
      rw [hv_dir, Units.coe_mul, map_mul, hnorm_sign ζ hζ, one_mul, norm_zpow_unit, hε_norm]
    have h2 : (-1 : ℚ) ^ (2 * t + 1) = -1 := by
      rw [zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_mul, zpow_two]
      norm_num
    rw [h2, hv_norm] at h1
    norm_num at h1
  obtain ⟨k, rfl⟩ := hm_even
  have hζ_one : ζ = 1 := by
    rcases hζ with rfl | rfl
    · rfl
    · exfalso
      let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
      obtain ⟨r, hr_pos, hr_eq⟩ := hv_pos φ
      have hreal : ComplexEmbedding.IsReal φ := IsTotallyReal.complexEmbedding_isReal φ
      have hconj : starRingEnd ℂ (φ (ε : K)) = φ (ε : K) := by
        have h1 := RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hreal) (ε : K)
        simpa [ComplexEmbedding.conjugate_coe_eq] using h1
      have him : (φ (ε : K)).im = 0 := Complex.conj_eq_iff_im.mp hconj
      let s : ℝ := (φ (ε : K)).re
      have hε_real : φ (ε : K) = (s : ℂ) := by
        apply Complex.ext <;> simp [s, him]
      have hs_ne : s ≠ 0 := by
        intro h0
        have hzero : φ (ε : K) = 0 := by rw [hε_real, h0, Complex.ofReal_zero]
        exact Units.coe_ne_zero ε (φ.injective (by simp [hzero]))
      have hεk : φ ((ε ^ (k + k) : (RingOfIntegers K)ˣ) : K) = (((s ^ k) ^ 2 : ℝ) : ℂ) := by
        rw [Units.coe_zpow, map_zpow₀, hε_real, ← Complex.ofReal_zpow, zpow_add₀ hs_ne, ← sq]
      have hneg : φ (v : K) = -(((s ^ k) ^ 2 : ℝ) : ℂ) := by
        rw [hv_dir, neg_one_mul]
        have h1 : ((-ε ^ (k + k) : (RingOfIntegers K)ˣ) : K) =
            -((ε ^ (k + k) : (RingOfIntegers K)ˣ) : K) := by
          rw [Units.val_neg, map_neg]
        rw [h1, map_neg, hεk]
      rw [hr_eq] at hneg
      have hreq : r = -((s ^ k) ^ 2) := by
        have h := congr_arg Complex.re hneg
        simpa only [Complex.ofReal_re, Complex.neg_re] using h
      have hsq : 0 ≤ (s ^ k) ^ 2 := sq_nonneg _
      linarith
  have hv_sq : v = (ε ^ k) ^ 2 := by
    rw [hv_dir, hζ_one, one_mul, zpow_add, sq]
  let uL : (RingOfIntegers L)ˣ :=
    Units.map (algebraMap (RingOfIntegers K) (RingOfIntegers L)).toMonoidHom (ε ^ k)
  have huL_sq : uL ^ 2 = x := by
    rw [← map_pow, ← hv_sq, hv_eq]
  have hη_tors : w * uL⁻¹ ∈ Units.torsion L := by
    rw [Units.mem_torsion]
    intro pl
    have hpl_sq : (pl (uL : L)) ^ 2 = (pl (w : L)) ^ 2 := by
      calc
        (pl (uL : L)) ^ 2 = pl ((uL ^ 2 : (RingOfIntegers L)ˣ) : L) := by
          rw [Units.coe_pow, map_pow]
        _ = pl ((x : (RingOfIntegers L)ˣ) : L) := by rw [huL_sq]
        _ = pl (w : L) * pl (IsCMField.complexConj L (w : L)) := by
          change pl ((w : L) * IsCMField.complexConj L (w : L)) = _
          exact map_mul pl _ _
        _ = (pl (w : L)) ^ 2 := by
          rw [IsCMField.infinitePlace_complexConj L pl, sq]
    have hpl_eq : pl (uL : L) = pl (w : L) := by
      have h1 : 0 ≤ pl (uL : L) := apply_nonneg pl _
      have h2 : 0 ≤ pl (w : L) := apply_nonneg pl _
      nlinarith
    have hpos : pl (uL : L) ≠ 0 := (Units.pos_at_place uL pl).ne'
    have hinv : ((uL⁻¹ : (RingOfIntegers L)ˣ) : L) = (uL : L)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← Units.coe_mul, inv_mul_cancel, Units.coe_one]
    rw [Units.coe_mul, map_mul, hinv, map_inv₀, ← hpl_eq, mul_inv_cancel₀ hpos]
  have hw_eq : w = (w * uL⁻¹) * uL := by simp
  rw [hw_eq]
  exact Subgroup.mul_mem_sup hη_tors ⟨ε ^ k, rfl⟩

end Part1

section Part2

private lemma irreducible_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} (hx : Irreducible x) : Irreducible (e x) := by
  refine ⟨fun hu => hx.not_isUnit ?_, fun a b hab => ?_⟩
  · have h1 := hu.map e.symm.toRingHom
    simpa using h1
  · have h1 : x = e.symm a * e.symm b := by
      apply e.injective
      simp [hab]
    rcases hx.isUnit_or_isUnit h1 with ha | hb
    · left
      have ha' := ha.map e.toRingHom
      simpa using ha'
    · right
      have hb' := hb.map e.toRingHom
      simpa using hb'

private lemma coeff_comp_neg_X (p : Polynomial ℚ) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1 : ℚ) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial m a =>
    rw [Polynomial.monomial_comp, show (-X : Polynomial ℚ) = C (-1 : ℚ) * X by simp,
      mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp

private lemma irreducible_of_natDegree_two {F : Type*} [Field F] {p : Polynomial F}
    (hp_deg : p.natDegree = 2) (hno : ∀ x : F, p.eval x ≠ 0) : Irreducible p := by
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0] at hp_deg
    simp at hp_deg
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ha_nu, hb_nu⟩
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hab
      exact hp_ne hab
    have hb_ne : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hab
      exact hp_ne hab
    have ha_pos : 1 ≤ a.natDegree := by
      by_contra h0
      have hd : a.natDegree = 0 := by omega
      exact ha_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree ha_ne, hd]; rfl))
    have hb_pos : 1 ≤ b.natDegree := by
      by_contra h0
      have hd : b.natDegree = 0 := by omega
      exact hb_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hb_ne, hd]; rfl))
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hp_deg]
    have ha1 : a.natDegree = 1 := by omega
    have hlc : a.coeff 1 ≠ 0 := by
      have h := Polynomial.leadingCoeff_ne_zero.mpr ha_ne
      rwa [Polynomial.leadingCoeff, ha1] at h
    have ha_eq : a = C (a.coeff 1) * X + C (a.coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < n + 2)]
    let r : F := -(a.coeff 0) * (a.coeff 1)⁻¹
    have har : a.eval r = 0 := by
      rw [ha_eq]
      simp only [eval_add, eval_mul, eval_C, eval_X, r]
      field_simp [hlc]
      ring
    have hpr : p.eval r = 0 := by
      rw [hab, eval_mul, har, zero_mul]
    exact hno r hpr

private noncomputable def fZ : Polynomial ℤ := X ^ 4 - 4 * X ^ 3 + X ^ 2 + 4 * X - 1
private noncomputable def fQ : Polynomial ℚ := X ^ 4 - 4 * X ^ 3 + X ^ 2 + 4 * X - 1
private noncomputable def gZ : Polynomial ℤ := X ^ 4 - 8 * X ^ 3 + 19 * X ^ 2 - 14 * X + 1
private noncomputable def gQ : Polynomial ℚ := X ^ 4 - 8 * X ^ 3 + 19 * X ^ 2 - 14 * X + 1

private lemma fZ_map_rat : fZ.map (algebraMap ℤ ℚ) = fQ := by
  simp [fZ, fQ]

private lemma gZ_map_rat : gZ.map (algebraMap ℤ ℚ) = gQ := by
  simp [gZ, gQ]

private lemma fQ_comp_sub_one : fQ.comp (X - 1) = gQ := by
  simp only [fQ, gQ, sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp]
  ring

private lemma fZ_comp_sub_one : fZ.comp (X - 1) = gZ := by
  simp only [fZ, gZ, sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp]
  ring

private lemma fZ_monic : fZ.Monic := by
  have hdeg : fZ.natDegree = 4 := by unfold fZ; compute_degree!
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
  unfold fZ
  compute_degree!

private lemma fQ_monic : fQ.Monic := by
  rw [← fZ_map_rat]
  exact fZ_monic.map _

private lemma fQ_natDegree : fQ.natDegree = 4 := by
  unfold fQ
  compute_degree!

private lemma gZ_monic : gZ.Monic := by
  have hdeg : gZ.natDegree = 4 := by unfold gZ; compute_degree!
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
  unfold gZ
  compute_degree!

private lemma gQ_monic : gQ.Monic := by
  rw [← gZ_map_rat]
  exact gZ_monic.map _

private lemma gQ_natDegree : gQ.natDegree = 4 := by
  unfold gQ
  compute_degree!

private lemma fZ_map_zmod3_eq :
    fZ.map (Int.castRingHom (ZMod 3)) =
      (X ^ 4 + 2 * X ^ 3 + X ^ 2 + X + 2 : Polynomial (ZMod 3)) := by
  simp only [fZ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
    rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  linear_combination (-2 * X ^ 3 + X - 1) * h3

private lemma zmod3_no_root : ∀ x : ZMod 3, x ^ 4 + 2 * x ^ 3 + x ^ 2 + x + 2 ≠ 0 := by decide

private lemma zmod3_no_quad : ∀ a0 a1 b0 b1 : ZMod 3,
    ¬ (a1 + b1 = 2 ∧ a0 + a1 * b1 + b0 = 1 ∧ a0 * b1 + a1 * b0 = 1 ∧ a0 * b0 = 2) := by decide

private lemma fZ_map_zmod3_irred : Irreducible (fZ.map (Int.castRingHom (ZMod 3))) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [fZ_map_zmod3_eq]
  let p : Polynomial (ZMod 3) := X ^ 4 + 2 * X ^ 3 + X ^ 2 + X + 2
  change Irreducible p
  have hp_deg : p.natDegree = 4 := by unfold p; compute_degree!
  have hp_monic : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_deg]
    unfold p
    compute_degree!
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hno_root : ∀ x : ZMod 3, p.eval x ≠ 0 := by
    intro x
    simp only [p, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    exact zmod3_no_root x
  have hno_quad : ∀ a0 a1 b0 b1 : ZMod 3,
      ¬ (a1 + b1 = 2 ∧ a0 + a1 * b1 + b0 = 1 ∧ a0 * b1 + a1 * b0 = 1 ∧ a0 * b0 = 2) :=
    zmod3_no_quad
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ha_nu, hb_nu⟩
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hab
      exact hp_ne hab
    have hb_ne : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hab
      exact hp_ne hab
    have ha_pos : 1 ≤ a.natDegree := by
      by_contra h0
      have hd : a.natDegree = 0 := by omega
      exact ha_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree ha_ne, hd]; rfl))
    have hb_pos : 1 ≤ b.natDegree := by
      by_contra h0
      have hd : b.natDegree = 0 := by omega
      exact hb_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hb_ne, hd]; rfl))
    have hsum : a.natDegree + b.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hp_deg]
    have hroot_of_deg1 : ∀ q : Polynomial (ZMod 3), q ∣ p → q.natDegree = 1 → False := by
      intro q hq hq1
      have hq_ne : q ≠ 0 := by
        intro h0
        rw [h0] at hq1
        simp at hq1
      have hlc : q.coeff 1 ≠ 0 := by
        have h := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
        rwa [Polynomial.leadingCoeff, hq1] at h
      let r : ZMod 3 := -(q.coeff 0) * (q.coeff 1)⁻¹
      have hq_eq : q = C (q.coeff 1) * X + C (q.coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 2)]
      have hqr : q.eval r = 0 := by
        rw [hq_eq]
        simp only [eval_add, eval_mul, eval_C, eval_X, r]
        field_simp [hlc]
        ring
      rcases hq with ⟨c, hc⟩
      have hpr : p.eval r = 0 := by
        rw [hc, eval_mul, hqr, zero_mul]
      exact hno_root r hpr
    by_cases ha1 : a.natDegree = 1
    · exact hroot_of_deg1 a ⟨b, hab⟩ ha1
    · by_cases hb1 : b.natDegree = 1
      · exact hroot_of_deg1 b ⟨a, by rw [mul_comm, hab]⟩ hb1
      · have ha2 : a.natDegree = 2 := by omega
        have hb2 : b.natDegree = 2 := by omega
        let c := a.leadingCoeff
        have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha_ne
        let a' := C c⁻¹ * a
        let b' := C c * b
        have hab' : p = a' * b' := by
          rw [hab]
          simp only [a', b']
          have h1 : C c⁻¹ * a * (C c * b) = (C c⁻¹ * C c) * (a * b) := by ring
          rw [h1, ← C_mul, inv_mul_cancel₀ hc, map_one, one_mul]
        have ha'_monic : a'.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            inv_mul_cancel₀ hc]
        have ha'_deg : a'.natDegree = 2 := by
          rw [Polynomial.natDegree_C_mul (inv_ne_zero hc), ha2]
        have hb'_monic : b'.Monic := by
          have hlc := congr_arg Polynomial.leadingCoeff hab'
          rw [hp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, ha'_monic.leadingCoeff,
            one_mul] at hlc
          exact hlc.symm
        have hb'_deg : b'.natDegree = 2 := by
          rw [Polynomial.natDegree_C_mul hc, hb2]
        let a0 : ZMod 3 := a'.coeff 0
        let a1 : ZMod 3 := a'.coeff 1
        let b0 : ZMod 3 := b'.coeff 0
        let b1 : ZMod 3 := b'.coeff 1
        have ha'_eq : a' = X ^ 2 + C a1 * X + C a0 := by
          ext n
          rcases n with _ | _ | _ | n
          · simp [a0]
          · simp [a1]
          · have h2 : a'.coeff 2 = 1 := by
              rw [← ha'_deg]
              exact ha'_monic.leadingCoeff
            simp [h2]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a'.natDegree < n + 3)]
        have hb'_eq : b' = X ^ 2 + C b1 * X + C b0 := by
          ext n
          rcases n with _ | _ | _ | n
          · simp [b0]
          · simp [b1]
          · have h2 : b'.coeff 2 = 1 := by
              rw [← hb'_deg]
              exact hb'_monic.leadingCoeff
            simp [h2]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : b'.natDegree < n + 3)]
        have hmul : a' * b' =
            X ^ 4 + C (a1 + b1) * X ^ 3 +
            C (a0 + a1 * b1 + b0) * X ^ 2 +
            C (a0 * b1 + a1 * b0) * X +
            C (a0 * b0) := by
          rw [ha'_eq, hb'_eq]
          simp only [map_add, map_mul]
          ring
        rw [hmul] at hab'
        have hp_C : p = X ^ 4 + C (2 : ZMod 3) * X ^ 3 + X ^ 2 + X + C (2 : ZMod 3) := by
          simp only [p, map_ofNat]
        rw [hp_C] at hab'
        have hc3 : a1 + b1 = 2 := by
          have h := congr_arg (fun q : Polynomial (ZMod 3) => q.coeff 3) hab'
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h
          simpa using h.symm
        have hc2 : a0 + a1 * b1 + b0 = 1 := by
          have h := congr_arg (fun q : Polynomial (ZMod 3) => q.coeff 2) hab'
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h
          simpa using h.symm
        have hc1 : a0 * b1 + a1 * b0 = 1 := by
          have h := congr_arg (fun q : Polynomial (ZMod 3) => q.coeff 1) hab'
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h
          simpa using h.symm
        have hc0 : a0 * b0 = 2 := by
          have h := congr_arg (fun q : Polynomial (ZMod 3) => q.coeff 0) hab'
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h
          simpa using h.symm
        exact hno_quad a0 a1 b0 b1 ⟨hc3, hc2, hc1, hc0⟩

private lemma fZ_irred : Irreducible fZ :=
  Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) fZ fZ_monic
    fZ_map_zmod3_irred

private lemma fQ_irred : Irreducible fQ := by
  rw [← fZ_map_rat]
  exact (fZ_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp fZ_irred

private lemma gQ_irred : Irreducible gQ := by
  let e : Polynomial ℚ ≃+* Polynomial ℚ :=
    (Polynomial.algEquivOfCompEqX (X - 1 : Polynomial ℚ) (X + 1 : Polynomial ℚ)
      (by simp) (by simp)).toRingEquiv
  have he : e fQ = gQ := fQ_comp_sub_one
  rw [← he]
  exact irreducible_of_ringEquiv e fQ_irred

private abbrev K4 : Type := AdjoinRoot fQ

private instance : Fact (Irreducible fQ) := ⟨fQ_irred⟩

private noncomputable def α4 : K4 := AdjoinRoot.root fQ

private noncomputable def v4 : K4 := α4 + 1

private lemma K4_finrank : Module.finrank ℚ K4 = 4 := by
  have h1 := (AdjoinRoot.powerBasis fQ_monic.ne_zero).finrank
  rw [AdjoinRoot.powerBasis_dim, fQ_natDegree] at h1
  convert h1

private lemma fQ_aeval_α4 : Polynomial.aeval α4 fQ = 0 := by
  rw [Polynomial.aeval_def]
  change Polynomial.eval₂ (algebraMap ℚ K4) (AdjoinRoot.root fQ) fQ = 0
  have hcomp : algebraMap ℚ K4 = AdjoinRoot.of fQ := by
    ext q
    simp
  rw [hcomp]
  exact AdjoinRoot.eval₂_root fQ

private lemma α4_poly_eq : α4 ^ 4 - 4 * α4 ^ 3 + α4 ^ 2 + 4 * α4 - 1 = 0 := by
  have h := fQ_aeval_α4
  simp only [fQ, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, aeval_X] at h
  exact h

private lemma fZ_eval₂_α4 : fZ.eval₂ (algebraMap ℤ K4) α4 = 0 := by
  simp only [fZ, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one, eval₂_ofNat]
  exact α4_poly_eq

private lemma α4_isIntegral : IsIntegral ℤ α4 :=
  ⟨fZ, fZ_monic, fZ_eval₂_α4⟩

private lemma v4_isIntegral : IsIntegral ℤ v4 :=
  α4_isIntegral.add isIntegral_one

private lemma gQ_aeval_v4 : Polynomial.aeval v4 gQ = 0 := by
  rw [← fQ_comp_sub_one, Polynomial.aeval_comp]
  have hv : Polynomial.aeval v4 (X - 1 : Polynomial ℚ) = α4 := by
    simp [v4]
  rw [hv]
  exact fQ_aeval_α4

private lemma gZ_eval₂_v4 : gZ.eval₂ (algebraMap ℤ K4) v4 = 0 := by
  rw [← fZ_comp_sub_one, Polynomial.eval₂_comp]
  have hv : (X - 1 : Polynomial ℤ).eval₂ (algebraMap ℤ K4) v4 = α4 := by
    simp [v4]
  rw [hv]
  exact fZ_eval₂_α4

private lemma minpoly_α4 : minpoly ℚ α4 = fQ :=
  (minpoly.eq_of_irreducible_of_monic fQ_irred fQ_aeval_α4 fQ_monic).symm

private lemma minpoly_v4 : minpoly ℚ v4 = gQ :=
  (minpoly.eq_of_irreducible_of_monic gQ_irred gQ_aeval_v4 gQ_monic).symm

private lemma fQ_four_real_roots :
    ∃ r1 r2 r3 r4 : ℝ,
      -1 < r1 ∧ r1 < 0 ∧ 0 < r2 ∧ r2 < 1 ∧ 1 < r3 ∧ r3 < 2 ∧ 2 < r4 ∧ r4 < 4 ∧
      (fQ.map (algebraMap ℚ ℝ)).eval r1 = 0 ∧
      (fQ.map (algebraMap ℚ ℝ)).eval r2 = 0 ∧
      (fQ.map (algebraMap ℚ ℝ)).eval r3 = 0 ∧
      (fQ.map (algebraMap ℚ ℝ)).eval r4 = 0 := by
  let pR : Polynomial ℝ := fQ.map (algebraMap ℚ ℝ)
  have hcont : Continuous (fun x : ℝ => pR.eval x) := pR.continuous
  have heval : ∀ x : ℝ, pR.eval x = x ^ 4 - 4 * x ^ 3 + x ^ 2 + 4 * x - 1 := by
    intro x
    simp [pR, fQ]
  have h_m1 : pR.eval (-1) = 1 := by rw [heval]; norm_num
  have h_0 : pR.eval 0 = -1 := by rw [heval]; norm_num
  have h_1 : pR.eval 1 = 1 := by rw [heval]; norm_num
  have h_2 : pR.eval 2 = -5 := by rw [heval]; norm_num
  have h_4 : pR.eval 4 = 31 := by rw [heval]; norm_num
  have hr1 : (0 : ℝ) ∈ Set.Ioo (pR.eval 0) (pR.eval (-1)) := by
    rw [h_0, h_m1]; constructor <;> norm_num
  obtain ⟨r1, hr1_mem, hr1_eq⟩ :=
    intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0) hcont.continuousOn hr1
  have hr2 : (0 : ℝ) ∈ Set.Ioo (pR.eval 0) (pR.eval 1) := by
    rw [h_0, h_1]; constructor <;> norm_num
  obtain ⟨r2, hr2_mem, hr2_eq⟩ :=
    intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hr2
  have hr3 : (0 : ℝ) ∈ Set.Ioo (pR.eval 2) (pR.eval 1) := by
    rw [h_2, h_1]; constructor <;> norm_num
  obtain ⟨r3, hr3_mem, hr3_eq⟩ :=
    intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn hr3
  have hr4 : (0 : ℝ) ∈ Set.Ioo (pR.eval 2) (pR.eval 4) := by
    rw [h_2, h_4]; constructor <;> norm_num
  obtain ⟨r4, hr4_mem, hr4_eq⟩ :=
    intermediate_value_Ioo (by norm_num : (2 : ℝ) ≤ 4) hcont.continuousOn hr4
  exact ⟨r1, r2, r3, r4, hr1_mem.1, hr1_mem.2, hr2_mem.1, hr2_mem.2,
    hr3_mem.1, hr3_mem.2, hr4_mem.1, hr4_mem.2, hr1_eq, hr2_eq, hr3_eq, hr4_eq⟩

private lemma K4_embedding_α4_real_gt_neg_one (φ : K4 →+* ℂ) :
    ∃ r : ℝ, -1 < r ∧ φ α4 = (r : ℂ) := by
  obtain ⟨r1, r2, r3, r4, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, e1, e2, e3, e4⟩ :=
    fQ_four_real_roots
  let pC : Polynomial ℂ := fQ.map (algebraMap ℚ ℂ)
  have hpC_monic : pC.Monic := fQ_monic.map _
  have hpC_ne : pC ≠ 0 := hpC_monic.ne_zero
  have hpC_deg : pC.natDegree = 4 := by
    rw [Polynomial.Monic.natDegree_map fQ_monic, fQ_natDegree]
  have hrootC : ∀ r : ℝ, (fQ.map (algebraMap ℚ ℝ)).eval r = 0 → pC.eval (r : ℂ) = 0 := by
    intro r hr
    have h1 : pC = (fQ.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    rw [h1]
    have h2 : ((fQ.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ r) =
        algebraMap ℝ ℂ ((fQ.map (algebraMap ℚ ℝ)).eval r) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    simpa [hr] using h2
  let S : Finset ℂ := {(r1 : ℂ), (r2 : ℂ), (r3 : ℂ), (r4 : ℂ)}
  have hS_card : S.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Complex.ofReal_inj]
      linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ofReal_inj]
      push Not
      exact ⟨by linarith, by linarith⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ofReal_inj]
      push Not
      exact ⟨by linarith, by linarith, by linarith⟩
  have hS_sub : S ⊆ pC.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpC_ne, Polynomial.IsRoot]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hrootC r1 e1
    · exact hrootC r2 e2
    · exact hrootC r3 e3
    · exact hrootC r4 e4
  have hcard_le : pC.roots.toFinset.card ≤ S.card := by
    calc
      pC.roots.toFinset.card ≤ pC.roots.card := Multiset.toFinset_card_le _
      _ ≤ pC.natDegree := Polynomial.card_roots' pC
      _ = 4 := hpC_deg
      _ = S.card := hS_card.symm
  have hroots_eq : pC.roots.toFinset = S :=
    (Finset.eq_of_subset_of_card_le hS_sub hcard_le).symm
  have hφα_root : pC.eval (φ α4) = 0 := by
    have h1 := congr_arg φ α4_poly_eq
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, map_zero] at h1
    simpa [pC, fQ] using h1
  have hφα_mem : φ α4 ∈ S := by
    rw [← hroots_eq, Multiset.mem_toFinset, Polynomial.mem_roots hpC_ne]
    exact hφα_root
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hφα_mem
  rcases hφα_mem with h | h | h | h
  · exact ⟨r1, h1a, h⟩
  · exact ⟨r2, by linarith, h⟩
  · exact ⟨r3, by linarith, h⟩
  · exact ⟨r4, by linarith, h⟩

private lemma K4_totallyReal : IsTotallyReal K4 := by
  refine ⟨fun w => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  ext x
  · change starRingEnd ℂ (w.embedding (AdjoinRoot.of fQ x)) = w.embedding (AdjoinRoot.of fQ x)
    have hq : w.embedding (AdjoinRoot.of fQ x) = ((x : ℝ) : ℂ) := by
      have h1 : AdjoinRoot.of fQ x = algebraMap ℚ K4 x := by simp
      rw [h1]
      simp
    rw [hq]
    exact Complex.conj_ofReal _
  · obtain ⟨r, _, hr⟩ := K4_embedding_α4_real_gt_neg_one w.embedding
    change starRingEnd ℂ (w.embedding α4) = w.embedding α4
    rw [hr]
    exact Complex.conj_ofReal r

private lemma K4_v4_pos (φ : K4 →+* ℂ) : ∃ r : ℝ, 0 < r ∧ φ v4 = (r : ℂ) := by
  obtain ⟨r, hr, hφ⟩ := K4_embedding_α4_real_gt_neg_one φ
  refine ⟨r + 1, by linarith, ?_⟩
  simp [v4, hφ]

private lemma K4_exists_neg_norm_unit :
    ∃ u : (RingOfIntegers K4)ˣ, u ≠ 1 ∧ u ≠ -1 ∧
      Algebra.norm ℚ ((u : RingOfIntegers K4) : K4) = -1 := by
  let invVal : K4 := α4 ^ 3 - 4 * α4 ^ 2 + α4 + 4
  have hinv_int : IsIntegral ℤ invVal := by
    refine (((α4_isIntegral.pow 3).sub ((isIntegral_natCast (a := 4)).mul
      (α4_isIntegral.pow 2))).add α4_isIntegral).add (isIntegral_natCast (a := 4))
  have hmul : α4 * invVal = 1 := by
    have h := α4_poly_eq
    dsimp only [invVal]
    linear_combination h
  let u : (RingOfIntegers K4)ˣ :=
    { val := ⟨α4, α4_isIntegral⟩
      inv := ⟨invVal, hinv_int⟩
      val_inv := Subtype.ext hmul
      inv_val := Subtype.ext (by change invVal * α4 = 1; rw [mul_comm]; exact hmul) }
  refine ⟨u, ?_, ?_, ?_⟩
  · intro h1
    have hα : α4 = 1 := congr_arg (fun z : (RingOfIntegers K4)ˣ => (z : K4)) h1
    have h := α4_poly_eq
    rw [hα] at h
    norm_num at h
  · intro h1
    have hα : α4 = -1 := congr_arg (fun z : (RingOfIntegers K4)ˣ => (z : K4)) h1
    have h := α4_poly_eq
    rw [hα] at h
    norm_num at h
  · change Algebra.norm ℚ α4 = -1
    have hpb := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
      (AdjoinRoot.powerBasis fQ_monic.ne_zero)
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.powerBasis_dim, fQ_natDegree] at hpb
    have hnorm_eq : Algebra.norm ℚ α4 = (-1 : ℚ) ^ 4 * (minpoly ℚ α4).coeff 0 := by
      convert! hpb
    rw [hnorm_eq, minpoly_α4]
    have hc0 : fQ.coeff 0 = -1 := by simp [fQ]
    rw [hc0]
    norm_num

private lemma zmod5_no_root : ∀ x : ZMod 5, x ^ 2 - 3 ≠ 0 := by decide

private lemma zmod5_five_eq_zero : (5 : ZMod 5) = 0 := by decide

private lemma zmod5_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private lemma zmod5_quad_irred : Irreducible (X ^ 2 - C (3 : ZMod 5) : Polynomial (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply irreducible_of_natDegree_two
  · compute_degree!
  · intro x
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    exact zmod5_no_root x

private lemma v4_not_sq : ∀ β : K4, β ^ 2 ≠ v4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro β hβ
  have hx2_deg_ne : (X ^ 2 : Polynomial ℤ).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_X_pow]
    decide
  have hβ_int : IsIntegral ℤ β := by
    refine ⟨gZ.comp (X ^ 2), gZ_monic.comp (Polynomial.monic_X_pow 2) hx2_deg_ne, ?_⟩
    rw [Polynomial.eval₂_comp]
    have hx : (X ^ 2 : Polynomial ℤ).eval₂ (algebraMap ℤ K4) β = v4 := by
      simpa using hβ
    rw [hx]
    exact gZ_eval₂_v4
  let h : Polynomial ℤ := minpoly ℤ β
  have hh_monic : h.Monic := minpoly.monic hβ_int
  have hh_map : h.map (algebraMap ℤ ℚ) = minpoly ℚ β :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ_int).symm
  let hQ : Polynomial ℚ := minpoly ℚ β
  have hhQ_monic : hQ.Monic := minpoly.monic hβ_int.tower_top
  have hhQ_irred : Irreducible hQ := minpoly.irreducible hβ_int.tower_top
  have hhQ_deg : hQ.natDegree = 4 := by
    have hle : hQ.natDegree ≤ 4 := by
      have h1 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set K4)) = hQ.natDegree :=
        IntermediateField.adjoin.finrank hβ_int.tower_top
      have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set K4)) ≤
          Module.finrank ℚ K4 :=
        Submodule.finrank_le (IntermediateField.adjoin ℚ ({β} : Set K4)).toSubmodule
      rw [K4_finrank] at h2
      omega
    have hge : 4 ≤ hQ.natDegree := by
      have hsub : IntermediateField.adjoin ℚ ({v4} : Set K4) ≤
          IntermediateField.adjoin ℚ ({β} : Set K4) := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        simp only [Set.mem_singleton_iff] at hy
        rw [hy, ← hβ]
        exact pow_mem (IntermediateField.subset_adjoin ℚ {β} (Set.mem_singleton β)) 2
      have h1 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({v4} : Set K4)) =
          (minpoly ℚ v4).natDegree := IntermediateField.adjoin.finrank v4_isIntegral.tower_top
      have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set K4)) = hQ.natDegree :=
        IntermediateField.adjoin.finrank hβ_int.tower_top
      have h3 := Submodule.finrank_mono
        (show (IntermediateField.adjoin ℚ ({v4} : Set K4)).toSubmodule ≤
          (IntermediateField.adjoin ℚ ({β} : Set K4)).toSubmodule from hsub)
      rw [minpoly_v4, gQ_natDegree] at h1
      change Module.finrank ℚ (IntermediateField.adjoin ℚ ({v4} : Set K4)) ≤
        Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set K4)) at h3
      omega
    omega
  let eNeg : Polynomial ℚ ≃+* Polynomial ℚ :=
    (Polynomial.algEquivOfCompEqX (-X : Polynomial ℚ) (-X : Polynomial ℚ)
      (by simp) (by simp)).toRingEquiv
  let h_neg : Polynomial ℤ := h.comp (-X)
  let hQ_neg : Polynomial ℚ := hQ.comp (-X)
  have hhQ_neg_irred : Irreducible hQ_neg := irreducible_of_ringEquiv eNeg hhQ_irred
  have hhQ_neg_map : h_neg.map (algebraMap ℤ ℚ) = hQ_neg := by
    simp only [h_neg, hQ_neg, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, hh_map]
    rfl
  have hhQ_neg_c4 : hQ_neg.coeff 4 = 1 := by
    have h1 := coeff_comp_neg_X hQ 4
    have h2 : hQ.coeff 4 = 1 := by
      rw [← hhQ_deg]
      exact hhQ_monic.leadingCoeff
    rw [h2] at h1
    norm_num at h1
    exact h1
  have hhQ_neg_deg : hQ_neg.natDegree = 4 := by
    have hdeg_le : hQ_neg.natDegree ≤ 4 := by
      calc
        hQ_neg.natDegree ≤ hQ.natDegree * (-X : Polynomial ℚ).natDegree :=
          Polynomial.natDegree_comp_le
        _ = 4 := by simp [hhQ_deg]
    exact le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hhQ_neg_c4]; norm_num))
  have hhQ_neg_monic : hQ_neg.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hhQ_neg_deg, hhQ_neg_c4]
  have hhQ_ne : hQ ≠ hQ_neg := by
    intro heq
    have hc1 : hQ.coeff 1 = 0 := by
      have h1 := coeff_comp_neg_X hQ 1
      change hQ_neg.coeff 1 = (-1 : ℚ) ^ 1 * hQ.coeff 1 at h1
      rw [← heq] at h1
      linarith
    have hc3 : hQ.coeff 3 = 0 := by
      have h3 := coeff_comp_neg_X hQ 3
      change hQ_neg.coeff 3 = (-1 : ℚ) ^ 3 * hQ.coeff 3 at h3
      rw [← heq] at h3
      linarith
    let r : Polynomial ℚ := X ^ 2 + C (hQ.coeff 2) * X + C (hQ.coeff 0)
    have hr_comp : r.comp (X ^ 2) = hQ := by
      have hr_expand : r.comp (X ^ 2) = X ^ 4 + C (hQ.coeff 2) * X ^ 2 + C (hQ.coeff 0) := by
        simp only [r, add_comp, mul_comp, pow_comp, X_comp, C_comp]
        ring
      rw [hr_expand]
      ext n
      rcases n with _ | _ | _ | _ | _ | n
      · simp
      · simp [hc1]
      · simp
      · simp [hc3]
      · have hc4 : hQ.coeff 4 = 1 := by
          rw [← hhQ_deg]
          exact hhQ_monic.leadingCoeff
        simp [hc4]
      · have hzero : hQ.coeff (n + 5) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : hQ.natDegree < n + 5)
        have hleft : (X ^ 4 + C (hQ.coeff 2) * X ^ 2 + C (hQ.coeff 0) : Polynomial ℚ).coeff (n + 5) =
            0 := by
          have hd : (X ^ 4 + C (hQ.coeff 2) * X ^ 2 + C (hQ.coeff 0) : Polynomial ℚ).natDegree ≤ 4 := by
            compute_degree!
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hleft, hzero]
    have hr_aeval : Polynomial.aeval v4 r = 0 := by
      rw [← hβ]
      have h1 : Polynomial.aeval (β ^ 2) r = Polynomial.aeval β (r.comp (X ^ 2)) := by
        rw [Polynomial.aeval_comp]
        simp
      rw [h1, hr_comp]
      exact minpoly.aeval ℚ β
    have hr_ne : r ≠ 0 := by
      intro h0
      have h2 := congr_arg (fun q : Polynomial ℚ => q.coeff 2) h0
      simp [r] at h2
    have hdvd : gQ ∣ r := by
      rw [← minpoly_v4]
      exact minpoly.dvd ℚ v4 hr_aeval
    have hle : gQ.natDegree ≤ r.natDegree := Polynomial.natDegree_le_of_dvd hdvd hr_ne
    have hr_deg : r.natDegree ≤ 2 := by
      unfold r
      compute_degree!
    rw [gQ_natDegree] at hle
    omega
  have hx2Q_deg_ne : (X ^ 2 : Polynomial ℚ).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_X_pow]
    decide
  have hgQ2_monic : (gQ.comp (X ^ 2)).Monic :=
    gQ_monic.comp (Polynomial.monic_X_pow 2) hx2Q_deg_ne
  have hgQ2_deg : (gQ.comp (X ^ 2)).natDegree = 8 := by
    rw [Polynomial.natDegree_comp, gQ_natDegree, Polynomial.natDegree_X_pow]
  have hdvd1 : hQ ∣ gQ.comp (X ^ 2) := by
    apply minpoly.dvd ℚ β
    rw [Polynomial.aeval_comp]
    simpa [hβ] using gQ_aeval_v4
  have hdvd2 : hQ_neg ∣ gQ.comp (X ^ 2) := by
    have hmin_neg : minpoly ℚ (-β) = hQ_neg := by
      refine (minpoly.eq_of_irreducible_of_monic hhQ_neg_irred ?_ hhQ_neg_monic).symm
      rw [Polynomial.aeval_comp]
      simp [hQ, minpoly.aeval]
    rw [← hmin_neg]
    apply minpoly.dvd ℚ (-β)
    rw [Polynomial.aeval_comp]
    simpa [hβ] using gQ_aeval_v4
  have hnot_dvd : ¬ hQ ∣ hQ_neg := by
    rintro ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hc
      exact hhQ_neg_monic.ne_zero hc
    have hc_deg : c.natDegree = 0 := by
      have h1 := congr_arg Polynomial.natDegree hc
      rw [Polynomial.natDegree_mul hhQ_monic.ne_zero hc_ne, hhQ_deg, hhQ_neg_deg] at h1
      omega
    have hc_lc : c.leadingCoeff = 1 := by
      have h1 := congr_arg Polynomial.leadingCoeff hc
      rw [Polynomial.leadingCoeff_mul, hhQ_monic.leadingCoeff, hhQ_neg_monic.leadingCoeff,
        one_mul] at h1
      exact h1.symm
    have hc_one : c = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg]
      have h0 : c.coeff 0 = 1 := by
        rwa [← hc_deg]
      rw [h0, map_one]
    rw [hc_one, mul_one] at hc
    exact hhQ_ne hc.symm
  have hcop : IsCoprime hQ hQ_neg :=
    hhQ_irred.coprime_iff_not_dvd.mpr hnot_dvd
  have hmul_dvd : hQ * hQ_neg ∣ gQ.comp (X ^ 2) :=
    hcop.mul_dvd hdvd1 hdvd2
  have hmul_eq_Q : hQ * hQ_neg = gQ.comp (X ^ 2) := by
    rcases hmul_dvd with ⟨c, hc⟩
    have hmul_monic : (hQ * hQ_neg).Monic := hhQ_monic.mul hhQ_neg_monic
    have hmul_deg : (hQ * hQ_neg).natDegree = 8 := by
      rw [Polynomial.natDegree_mul hhQ_monic.ne_zero hhQ_neg_monic.ne_zero, hhQ_deg, hhQ_neg_deg]
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hc
      exact hgQ2_monic.ne_zero hc
    have hc_deg : c.natDegree = 0 := by
      have h1 := congr_arg Polynomial.natDegree hc
      rw [Polynomial.natDegree_mul hmul_monic.ne_zero hc_ne, hmul_deg, hgQ2_deg] at h1
      omega
    have hc_lc : c.leadingCoeff = 1 := by
      have h1 := congr_arg Polynomial.leadingCoeff hc
      rw [Polynomial.leadingCoeff_mul, hmul_monic.leadingCoeff, hgQ2_monic.leadingCoeff,
        one_mul] at h1
      exact h1.symm
    have hc_one : c = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg]
      have h0 : c.coeff 0 = 1 := by
        rwa [← hc_deg]
      rw [h0, map_one]
    rw [hc_one, mul_one] at hc
    exact hc.symm
  have hmul_eq_Z : h * h_neg = gZ.comp (X ^ 2) := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    rw [Polynomial.map_mul, hh_map, hhQ_neg_map, Polynomial.map_comp, gZ_map_rat,
      Polynomial.map_pow, Polynomial.map_X]
    exact hmul_eq_Q
  let φ5 : ℤ →+* ZMod 5 := Int.castRingHom (ZMod 5)
  let h5 : Polynomial (ZMod 5) := h.map φ5
  let p5 : Polynomial (ZMod 5) := X ^ 2 - C (3 : ZMod 5)
  let q5 : Polynomial (ZMod 5) := X ^ 6 + 4 * X ^ 2 + 3
  have h5_zero : (5 : Polynomial (ZMod 5)) = 0 := by
    rw [← map_ofNat C 5, zmod5_five_eq_zero, map_zero]
  have h5_eq : h5 * h5.comp (-X) = p5 * q5 := by
    have h1 := congr_arg (Polynomial.map φ5) hmul_eq_Z
    rw [Polynomial.map_mul, show h_neg.map φ5 = h5.comp (-X) by
      simp [h_neg, h5, Polynomial.map_comp]] at h1
    rw [h1]
    have hg5 : (gZ.comp (X ^ 2)).map φ5 =
        (X ^ 8 - 8 * X ^ 6 + 19 * X ^ 4 - 14 * X ^ 2 + 1 : Polynomial (ZMod 5)) := by
      have hgZ2 : gZ.comp (X ^ 2) =
          X ^ 8 - 8 * X ^ 6 + 19 * X ^ 4 - 14 * X ^ 2 + 1 := by
        simp only [gZ, sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp]
        ring
      rw [hgZ2]
      change Polynomial.mapRingHom φ5 (X ^ 8 - 8 * X ^ 6 + 19 * X ^ 4 - 14 * X ^ 2 + 1) = _
      simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
        Polynomial.coe_mapRingHom, Polynomial.map_X]
    rw [hg5]
    simp only [p5, q5]
    rw [show C (3 : ZMod 5) = (3 : Polynomial (ZMod 5)) by exact map_ofNat C 3]
    linear_combination (-X ^ 6 + 3 * X ^ 4 - X ^ 2 + 2) * h5_zero
  have hp5_prime : Prime p5 :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp zmod5_quad_irred
  have hp5_dvd_prod : p5 ∣ h5 * h5.comp (-X) := ⟨q5, h5_eq⟩
  have hp5_even : p5.comp (-X) = p5 := by
    simp [p5, sub_comp, pow_comp]
  have hp5_both : p5 ∣ h5 ∧ p5 ∣ h5.comp (-X) := by
    rcases hp5_prime.dvd_or_dvd hp5_dvd_prod with h1 | h2
    · refine ⟨h1, ?_⟩
      rcases h1 with ⟨c, hc⟩
      refine ⟨c.comp (-X), ?_⟩
      rw [hc, Polynomial.mul_comp, hp5_even]
    · refine ⟨?_, h2⟩
      rcases h2 with ⟨c, hc⟩
      refine ⟨c.comp (-X), ?_⟩
      have h3 := congr_arg (fun q : Polynomial (ZMod 5) => q.comp (-X)) hc
      rw [Polynomial.comp_assoc] at h3
      have hneg : (-X : Polynomial (ZMod 5)).comp (-X) = X := by simp
      rw [hneg, Polynomial.comp_X, Polynomial.mul_comp, hp5_even] at h3
      exact h3
  have hp5_sq_dvd : p5 * p5 ∣ p5 * q5 := by
    rw [← h5_eq]
    exact mul_dvd_mul hp5_both.1 hp5_both.2
  have hp5_dvd_q5 : p5 ∣ q5 :=
    (mul_dvd_mul_iff_left hp5_prime.ne_zero).mp hp5_sq_dvd
  have hq5_rem : q5 = p5 * (X ^ 4 + 3 * X ^ 2 + 3) + C (2 : ZMod 5) := by
    simp only [p5, q5]
    rw [show C (3 : ZMod 5) = (3 : Polynomial (ZMod 5)) by exact map_ofNat C 3,
      show C (2 : ZMod 5) = (2 : Polynomial (ZMod 5)) by exact map_ofNat C 2]
    linear_combination (2 * X ^ 2 + 2) * h5_zero
  have hp5_dvd_2 : p5 ∣ C (2 : ZMod 5) := by
    rw [hq5_rem] at hp5_dvd_q5
    exact (dvd_add_right (dvd_mul_right p5 _)).mp hp5_dvd_q5
  have hdeg_le : p5.natDegree ≤ (C (2 : ZMod 5)).natDegree :=
    Polynomial.natDegree_le_of_dvd hp5_dvd_2 (by
      intro h0
      have h2 := congr_arg (fun q : Polynomial (ZMod 5) => q.coeff 0) h0
      simp only [coeff_C_zero, coeff_zero] at h2
      exact zmod5_two_ne_zero h2)
  have hp5_deg : p5.natDegree = 2 := by
    unfold p5
    compute_degree!
  rw [hp5_deg, Polynomial.natDegree_C] at hdeg_le
  omega

private noncomputable def qK : Polynomial K4 := X ^ 2 + C v4

private lemma qK_natDegree : qK.natDegree = 2 := by
  unfold qK
  compute_degree!

private lemma qK_monic : qK.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, qK_natDegree]
  unfold qK
  compute_degree!

private lemma qK_irred : Irreducible qK := by
  apply irreducible_of_natDegree_two qK_natDegree
  intro x hx
  simp only [qK, eval_add, eval_pow, eval_X, eval_C] at hx
  let φ : K4 →+* ℂ := Classical.choice (inferInstance : Nonempty (K4 →+* ℂ))
  obtain ⟨r, hr_pos, hr_eq⟩ := K4_v4_pos φ
  have hreal : ComplexEmbedding.IsReal φ :=
    @IsTotallyReal.complexEmbedding_isReal K4 _ K4_totallyReal φ
  have hconj : starRingEnd ℂ (φ x) = φ x := by
    have h1 := RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hreal) x
    simpa [ComplexEmbedding.conjugate_coe_eq] using h1
  have him : (φ x).im = 0 := Complex.conj_eq_iff_im.mp hconj
  let t : ℝ := (φ x).re
  have hx_real : φ x = (t : ℂ) := by
    apply Complex.ext <;> simp [t, him]
  have h0 := congr_arg φ hx
  simp only [map_add, map_pow, map_zero, hr_eq, hx_real] at h0
  have hre := congr_arg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re, ← Complex.ofReal_pow] at hre
  have hsq : 0 ≤ t ^ 2 := sq_nonneg t
  linarith

private abbrev L8 : Type := AdjoinRoot qK

private instance : Fact (Irreducible qK) := ⟨qK_irred⟩

private noncomputable def w8 : L8 := AdjoinRoot.root qK

private lemma L8_finrank : Module.finrank K4 L8 = 2 := by
  have h1 := (AdjoinRoot.powerBasis qK_monic.ne_zero).finrank
  rw [AdjoinRoot.powerBasis_dim, qK_natDegree] at h1
  exact h1

private instance L8_numberField : NumberField L8 where
  to_charZero := charZero_of_injective_algebraMap (algebraMap K4 L8).injective
  to_finiteDimensional := by
    have : FiniteDimensional K4 L8 := (AdjoinRoot.powerBasis qK_monic.ne_zero).finite
    have : IsScalarTower ℚ K4 L8 := IsScalarTower.of_algebraMap_eq (fun q => by simp)
    exact Module.Finite.trans K4 L8

private lemma w8_sq : w8 ^ 2 = -algebraMap K4 L8 v4 := by
  have h : Polynomial.eval₂ (algebraMap K4 L8) w8 (X ^ 2 + C v4) = 0 := AdjoinRoot.eval₂_root qK
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma L8_totallyComplex : IsTotallyComplex L8 := by
  refine ⟨fun pl => ?_⟩
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff,
    ComplexEmbedding.isReal_iff]
  intro hreal
  let ψ : L8 →+* ℂ := pl.embedding
  let φ : K4 →+* ℂ := ψ.comp (algebraMap K4 L8)
  obtain ⟨r, hr_pos, hr_eq⟩ := K4_v4_pos φ
  have hconj : starRingEnd ℂ (ψ w8) = ψ w8 := by
    have h1 := RingHom.congr_fun hreal w8
    simpa [ComplexEmbedding.conjugate_coe_eq] using h1
  have him : (ψ w8).im = 0 := Complex.conj_eq_iff_im.mp hconj
  let t : ℝ := (ψ w8).re
  have hw_real : ψ w8 = (t : ℂ) := by
    apply Complex.ext <;> simp [t, him]
  have h1 := congr_arg ψ w8_sq
  simp only [map_pow, map_neg] at h1
  have h2 : ψ (algebraMap K4 L8 v4) = (r : ℂ) := hr_eq
  rw [h2, hw_real, ← Complex.ofReal_pow] at h1
  have hre := congr_arg Complex.re h1
  simp only [Complex.ofReal_re, Complex.neg_re] at hre
  have hsq : 0 ≤ t ^ 2 := sq_nonneg t
  linarith

private lemma part2 :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : NumberField K) (_ : NumberField L)
      (_ : Algebra K L),
      IsTotallyReal K ∧ IsTotallyComplex L ∧
      Module.finrank ℚ K = 4 ∧ Module.finrank K L = 2 ∧
      (∃ u : (RingOfIntegers K)ˣ, u ≠ 1 ∧ u ≠ -1 ∧
        Algebra.norm ℚ ((u : RingOfIntegers K) : K) = -1) ∧
      (OMA.S_mo_492198_c2.muTimesUnits K L).index = 2 := by
  have : IsTotallyReal K4 := K4_totallyReal
  have : IsTotallyComplex L8 := L8_totallyComplex
  have : Algebra.IsQuadraticExtension K4 L8 := ⟨L8_finrank⟩
  have : IsCMField L8 := IsCMField.ofCMExtension K4 L8
  refine ⟨K4, L8, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    K4_totallyReal, L8_totallyComplex, K4_finrank, L8_finrank, K4_exists_neg_norm_unit, ?_⟩
  have hindex12 : (OMA.S_mo_492198_c2.muTimesUnits K4 L8).index = 1 ∨
      (OMA.S_mo_492198_c2.muTimesUnits K4 L8).index = 2 := by
    rw [index_muTimesUnits_eq_indexRealUnits K4 L8]
    exact IsCMField.indexRealUnits_eq_one_or_two L8
  have hw8_int : IsIntegral ℤ w8 := by
    refine ⟨gZ.comp (-(X ^ 2)), ?_, ?_⟩
    · have h2 : gZ.comp (-(X ^ 2)) =
          X ^ 8 + 8 * X ^ 6 + 19 * X ^ 4 + 14 * X ^ 2 + 1 := by
        simp only [gZ, sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp]
        ring
      rw [h2]
      have hdeg : (X ^ 8 + 8 * X ^ 6 + 19 * X ^ 4 + 14 * X ^ 2 + 1 : Polynomial ℤ).natDegree = 8 := by
        compute_degree!
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      compute_degree!
    · rw [Polynomial.eval₂_comp]
      have hx : (-(X ^ 2 : Polynomial ℤ)).eval₂ (algebraMap ℤ L8) w8 = algebraMap K4 L8 v4 := by
        simp [w8_sq]
      rw [hx]
      have hcomp : algebraMap ℤ L8 = (algebraMap K4 L8).comp (algebraMap ℤ K4) := by
        ext z
        simp
      rw [hcomp, ← Polynomial.hom_eval₂ gZ (algebraMap ℤ K4) (algebraMap K4 L8) v4,
        gZ_eval₂_v4, map_zero]
  let vInv : K4 := -(v4 ^ 3) + 8 * v4 ^ 2 - 19 * v4 + 14
  have hvInv_int : IsIntegral ℤ vInv := by
    refine (((v4_isIntegral.pow 3).neg.add ((isIntegral_natCast (a := 8)).mul
      (v4_isIntegral.pow 2))).sub ((isIntegral_natCast (a := 19)).mul v4_isIntegral)).add
      (isIntegral_natCast (a := 14))
  have hv_mul_inv : v4 * vInv = 1 := by
    have h := gZ_eval₂_v4
    simp only [gZ, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one,
      eval₂_ofNat] at h
    dsimp only [vInv]
    linear_combination -h
  let wInv : L8 := -w8 * algebraMap K4 L8 vInv
  have hwInv_int : IsIntegral ℤ wInv :=
    hw8_int.neg.mul (hvInv_int.map (IsScalarTower.toAlgHom ℤ K4 L8))
  have hw_mul_inv : w8 * wInv = 1 := by
    dsimp only [wInv]
    calc
      w8 * (-w8 * algebraMap K4 L8 vInv) = -(w8 ^ 2) * algebraMap K4 L8 vInv := by ring
      _ = algebraMap K4 L8 v4 * algebraMap K4 L8 vInv := by rw [w8_sq, neg_neg]
      _ = algebraMap K4 L8 (v4 * vInv) := (map_mul _ _ _).symm
      _ = 1 := by rw [hv_mul_inv, map_one]
  let wU : (RingOfIntegers L8)ˣ :=
    { val := ⟨w8, hw8_int⟩
      inv := ⟨wInv, hwInv_int⟩
      val_inv := Subtype.ext hw_mul_inv
      inv_val := Subtype.ext (by change wInv * w8 = 1; rw [mul_comm]; exact hw_mul_inv) }
  have hwU_not_mem : wU ∉ OMA.S_mo_492198_c2.muTimesUnits K4 L8 := by
    intro hmem
    rw [OMA.S_mo_492198_c2.muTimesUnits, Subgroup.mem_sup] at hmem
    obtain ⟨ζ, hζ_tors, uL, huL_mem, hmul⟩ := hmem
    obtain ⟨u, rfl⟩ := huL_mem
    have hcoe : (ζ : L8) * algebraMap K4 L8 (u : K4) = w8 :=
      congr_arg (fun z : (RingOfIntegers L8)ˣ => (z : L8)) hmul
    have hsq : (ζ : L8) ^ 2 * algebraMap K4 L8 ((u : K4) ^ 2) = algebraMap K4 L8 (-v4) := by
      calc
        (ζ : L8) ^ 2 * algebraMap K4 L8 ((u : K4) ^ 2) =
            ((ζ : L8) * algebraMap K4 L8 (u : K4)) ^ 2 := by rw [mul_pow, map_pow]
        _ = w8 ^ 2 := by rw [hcoe]
        _ = algebraMap K4 L8 (-v4) := by rw [w8_sq, map_neg]
    have hu_ne : (u : K4) ≠ 0 := Units.coe_ne_zero u
    have hζ2_eq : (ζ : L8) ^ 2 = algebraMap K4 L8 (-v4 / (u : K4) ^ 2) := by
      rw [map_div₀, eq_div_iff (map_ne_zero_iff (algebraMap K4 L8) (algebraMap K4 L8).injective
        |>.mpr (pow_ne_zero 2 hu_ne))]
      exact hsq
    let ψ : L8 →+* ℂ := Classical.choice (inferInstance : Nonempty (L8 →+* ℂ))
    let φ : K4 →+* ℂ := ψ.comp (algebraMap K4 L8)
    obtain ⟨r, hr_pos, hr_eq⟩ := K4_v4_pos φ
    have hreal : ComplexEmbedding.IsReal φ := IsTotallyReal.complexEmbedding_isReal φ
    have hconj : starRingEnd ℂ (φ (u : K4)) = φ (u : K4) := by
      have h1 := RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hreal) (u : K4)
      simpa [ComplexEmbedding.conjugate_coe_eq] using h1
    have him : (φ (u : K4)).im = 0 := Complex.conj_eq_iff_im.mp hconj
    let t : ℝ := (φ (u : K4)).re
    have hu_real : φ (u : K4) = (t : ℂ) := by
      apply Complex.ext <;> simp [t, him]
    have ht_ne : t ≠ 0 := by
      intro h0
      have hzero : φ (u : K4) = 0 := by rw [hu_real, h0, Complex.ofReal_zero]
      exact hu_ne (φ.injective (by simp [hzero]))
    have hpos_ratio : 0 < r / t ^ 2 := div_pos hr_pos (sq_pos_of_ne_zero ht_ne)
    have hψζ2 : ψ ((ζ : L8) ^ 2) = ((-(r / t ^ 2) : ℝ) : ℂ) := by
      rw [hζ2_eq]
      change φ (-v4 / (u : K4) ^ 2) = _
      rw [map_div₀, map_neg, map_pow, hr_eq, hu_real]
      push_cast
      ring
    have hnorm_ζ2 : ‖ψ ((ζ : L8) ^ 2)‖ = 1 := by
      have h1 : ζ ^ 2 ∈ Units.torsion L8 := Subgroup.pow_mem (Units.torsion L8) hζ_tors 2
      have h2 : ‖ψ ((ζ ^ 2 : (RingOfIntegers L8)ˣ) : L8)‖ = 1 :=
        (Units.mem_torsion L8).mp h1 (InfinitePlace.mk ψ)
      rwa [Units.coe_pow] at h2
    rw [hψζ2, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hpos_ratio] at hnorm_ζ2
    have hζ2_neg_one : (ζ : L8) ^ 2 = -1 := by
      apply ψ.injective
      rw [hψζ2, hnorm_ζ2]
      simp
    rw [hζ2_neg_one, neg_one_mul, ← map_neg] at hsq
    have hv_eq_sq : -((u : K4) ^ 2) = -v4 := (algebraMap K4 L8).injective hsq
    exact v4_not_sq (u : K4) (neg_inj.mp hv_eq_sq)
  rcases hindex12 with h1 | h2
  · exfalso
    have htop := Subgroup.index_eq_one.mp h1
    exact hwU_not_mem (htop ▸ Subgroup.mem_top wU)
  · exact h2

end Part2

end Mo492198C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_492198_c2.main :=
  ⟨Mo492198C2Proof.part1, Mo492198C2Proof.part2⟩
