import OMAStatements.S_mo_319169

namespace OMA.Mo319169

open IsLocalRing Polynomial
open scoped TensorProduct

abbrev R0 := Polynomial ℂ
noncomputable abbrev p0 : Ideal R0 := Ideal.span {Polynomial.X}

lemma p0_isMaximal : p0.IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X

instance : p0.IsMaximal := p0_isMaximal

abbrev R := Localization.AtPrime p0

lemma p0_ne_bot : p0 ≠ ⊥ := by
  intro h
  have : (Polynomial.X : R0) ∈ p0 := Ideal.subset_span (Set.mem_singleton _)
  rw [h, Ideal.mem_bot] at this
  exact Polynomial.X_ne_zero this

instance : IsDiscreteValuationRing R :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R0 p0_ne_bot R

noncomputable def ev0 : R0 →+* ℂ := Polynomial.evalRingHom 0

lemma ev0_ne_zero_of_not_mem {f : R0} (hf : f ∉ p0) : IsUnit (ev0 f) := by
  rw [isUnit_iff_ne_zero]
  intro h
  apply hf
  rw [Ideal.mem_span_singleton]
  exact Polynomial.X_dvd_iff.mpr (by simpa [ev0, Polynomial.coeff_zero_eq_eval_zero] using h)

noncomputable def evR : R →+* ℂ :=
  IsLocalization.lift (M := p0.primeCompl) (g := ev0) (fun y => ev0_ne_zero_of_not_mem y.2)

lemma evR_surjective : Function.Surjective evR := by
  intro z
  refine ⟨algebraMap R0 R (Polynomial.C z), ?_⟩
  simp [evR, ev0]

lemma ker_evR : RingHom.ker evR = maximalIdeal R := by
  have hmax : (RingHom.ker evR).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective evR evR_surjective
  exact IsLocalRing.eq_maximalIdeal hmax

noncomputable def residueFieldEquiv : ResidueField R ≃+* ℂ :=
  (Ideal.quotEquivOfEq ker_evR.symm).trans
    (RingHom.quotientKerEquivOfSurjective evR_surjective)

instance : IsAlgClosed (ResidueField R) :=
  IsAlgClosed.of_ringEquiv _ _ residueFieldEquiv.symm

abbrev A := Polynomial R

noncomputable def π : R := algebraMap R0 R Polynomial.X

lemma evR_π : evR π = 0 := by
  simp [evR, π, ev0]

lemma span_π_eq_maximalIdeal : Ideal.span {π} = maximalIdeal R := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, ← ker_evR, RingHom.mem_ker]
    exact evR_π
  · intro x hx
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective p0.primeCompl x
    have hf0 : f.coeff 0 = 0 := by
      have h1 : evR (IsLocalization.mk' R f s) = 0 := by
        rw [← RingHom.mem_ker, ker_evR]; exact hx
      have hs : ev0 s.1 = evR (algebraMap R0 R s.1) := (IsLocalization.lift_eq (g := ev0) _ s.1).symm
      have h2 : evR (IsLocalization.mk' R f s) * ev0 s.1 = ev0 f := by
        rw [hs, ← map_mul, IsLocalization.mk'_spec]
        simp [evR]
      rw [h1, zero_mul] at h2
      simpa [ev0, Polynomial.coeff_zero_eq_eval_zero] using h2.symm
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hf0
    rw [Ideal.mem_span_singleton]
    refine ⟨IsLocalization.mk' R q s, ?_⟩
    rw [π, ← IsLocalization.mk'_one (M := p0.primeCompl) R Polynomial.X,
        ← IsLocalization.mk'_mul, one_mul, ← hq]

noncomputable def evA : A →+* ℂ := Polynomial.eval₂RingHom evR 0

lemma evA_surjective : Function.Surjective evA := by
  intro z
  refine ⟨Polynomial.C (algebraMap R0 R (Polynomial.C z)), ?_⟩
  simp [evA, evR, ev0]

noncomputable abbrev p : Ideal A := Ideal.span {Polynomial.C π, Polynomial.X}

lemma ker_evA : RingHom.ker evA = p := by
  ext f
  simp only [RingHom.mem_ker, evA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_at_zero]
  constructor
  · intro hf
    have h0 : f.coeff 0 ∈ Ideal.span {π} := by
      rw [span_π_eq_maximalIdeal, ← ker_evR, RingHom.mem_ker]
      exact hf
    rw [Ideal.mem_span_singleton] at h0
    obtain ⟨r, hr⟩ := h0
    have hX : Polynomial.X ∣ f - Polynomial.C (f.coeff 0) := by
      rw [Polynomial.X_dvd_iff]
      simp
    obtain ⟨g, hg⟩ := hX
    have hfeq : f = Polynomial.C r * Polynomial.C π + g * Polynomial.X := by
      calc f = Polynomial.C (f.coeff 0) + (f - Polynomial.C (f.coeff 0)) := by ring
        _ = Polynomial.C (π * r) + Polynomial.X * g := by rw [hg, hr]
        _ = Polynomial.C r * Polynomial.C π + g * Polynomial.X := by rw [map_mul]; ring
    rw [hfeq]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
  · intro hf
    have hle : p ≤ RingHom.ker evA := by
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · simp [RingHom.mem_ker, evA, evR_π]
      · simp [RingHom.mem_ker, evA]
    have hmem := hle hf
    simpa [RingHom.mem_ker, evA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_at_zero] using hmem

lemma p_isMaximal : p.IsMaximal := by
  rw [← ker_evA]
  exact RingHom.ker_isMaximal_of_surjective evA evA_surjective

instance : p.IsMaximal := p_isMaximal

lemma p_comap : p.comap (algebraMap R A) = maximalIdeal R := by
  ext r
  simp only [Ideal.mem_comap, ← ker_evA, ← ker_evR, RingHom.mem_ker, evA,
    Polynomial.algebraMap_eq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

lemma ringKrullDim_A : ringKrullDim A = 2 := by
  have hnf : ¬ IsField R := fun hf => by
    let : Field R := hf.toField
    exact IsDiscreteValuationRing.not_a_field R IsLocalRing.maximalIdeal_eq_bot
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, IsPrincipalIdealRing.ringKrullDim_eq_one R hnf]
  norm_num

/-! ### Special fiber is semistable -/

noncomputable def sfEquiv :
    OMA.S_mo_319169.SpecialFiber R A ≃ₐ[ResidueField R] Polynomial (ResidueField R) :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId (ResidueField R) (Polynomial (ResidueField R)))
      ((Polynomial.mapAlgHom (Algebra.ofId R (ResidueField R))).restrictScalars R)
      (fun _ _ => Commute.all _ _))
    (Polynomial.aeval (1 ⊗ₜ[R] Polynomial.X))
    (by
      apply Polynomial.algHom_ext
      simp)
    (by
      apply Algebra.TensorProduct.ext'
      intro c f
      induction f using Polynomial.induction_on' with
      | add f g hf hg =>
        simp [TensorProduct.tmul_add, map_add, hf, hg]
      | monomial n r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [← Polynomial.algebraMap_eq, Algebra.TensorProduct.tmul_pow]
        have h := TensorProduct.smul_tmul (R := R) r c (Polynomial.X ^ n : A)
        rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_eq] at h
        simpa [mul_comm (residue R r) c] using h)

lemma semistable_specialFiber :
    OMA.S_mo_319169.SemistableFiber (ResidueField R) (OMA.S_mo_319169.SpecialFiber R A) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun x ⟨n, hn⟩ => ?_⟩
    apply sfEquiv.injective
    rw [map_zero]
    have : (sfEquiv x) ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact eq_zero_of_pow_eq_zero this
  · rw [ringKrullDim_eq_of_ringEquiv sfEquiv.toRingEquiv,
      Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField (ResidueField R))]
    norm_num
  · intro q hq
    left
    let q' : Ideal (Polynomial (ResidueField R)) := q.map sfEquiv.toRingHom
    have hq' : q'.IsMaximal := Ideal.map_isMaximal_of_equiv sfEquiv.toRingEquiv
    have hq'_ne_bot : q' ≠ ⊥ := by
      intro hbot
      have hX_not_mem : (Polynomial.X : Polynomial (ResidueField R)) ∉ q' := by
        rw [hbot, Ideal.mem_bot]; exact Polynomial.X_ne_zero
      have htop : q' ⊔ Ideal.span {Polynomial.X} = ⊤ := by
        by_contra hne
        have heq := hq'.eq_of_le hne le_sup_left
        have hmem : (Polynomial.X : Polynomial (ResidueField R)) ∈ q' := by
          rw [heq]; exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
        exact hX_not_mem hmem
      rw [hbot, bot_sup_eq] at htop
      have h1 : (1 : Polynomial (ResidueField R)) ∈ Ideal.span {Polynomial.X} := by
        rw [htop]; trivial
      rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff] at h1
      simp at h1
    have : IsDiscreteValuationRing (Localization.AtPrime q') :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
        (Polynomial (ResidueField R)) hq'_ne_bot (Localization.AtPrime q')
    have hmap : Submonoid.map sfEquiv.toRingEquiv.toMonoidHom q.primeCompl = q'.primeCompl := by
      ext x
      simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, q']
      rw [Ideal.mem_map_iff_of_surjective sfEquiv.toRingHom sfEquiv.surjective]
      constructor
      · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
        exact hy ((sfEquiv.injective hzy) ▸ hz)
      · intro hx
        refine ⟨sfEquiv.symm x, fun h => hx ⟨sfEquiv.symm x, h, sfEquiv.apply_symm_apply x⟩,
          sfEquiv.apply_symm_apply x⟩
    have eLoc : Localization.AtPrime q ≃+* Localization.AtPrime q' :=
      IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime q) (Localization.AtPrime q')
        sfEquiv.toRingEquiv hmap
    exact IsRegularLocalRing.of_ringEquiv eLoc.symm

/-! ### Regularity of Localization.AtPrime p -/

instance : p.IsPrime := p_isMaximal.isPrime

lemma isRegularLocalRing_of_span_two {B : Type} [CommRing B] [IsDomain B] [IsNoetherianRing B]
    (P : Ideal B) [P.IsPrime] (x y : B) (hP : P = Ideal.span {x, y})
    (q1 : Ideal B) (hq1 : q1.IsPrime) (hbot : (⊥ : Ideal B) < q1) (hq1_lt : q1 < P) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  let L := Localization.AtPrime P
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le L
  have hgen : maximalIdeal L = Ideal.span {algebraMap B L x, algebraMap B L y} := by
    calc maximalIdeal L
        = Ideal.map (algebraMap B L) P := Localization.AtPrime.map_eq_maximalIdeal.symm
      _ = Ideal.map (algebraMap B L) (Ideal.span {x, y}) := congr_arg (Ideal.map _) hP
      _ = Ideal.span {algebraMap B L x, algebraMap B L y} := by rw [Ideal.map_span, Set.image_pair]
  have hle2 : ((maximalIdeal L).spanFinrank : WithBot ℕ∞) ≤ 2 := by
    have hcard : ({algebraMap B L x, algebraMap B L y} : Set L).ncard ≤ 2 := by
      exact (Set.ncard_insert_le _ _).trans (by simp)
    have hsf : (maximalIdeal L).spanFinrank ≤ 2 := by
      rw [hgen]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans hcard
    exact_mod_cast hsf
  have hge2 : (2 : WithBot ℕ∞) ≤ ringKrullDim L := by
    have hq1_le_P : q1 ≤ P := hq1_lt.le
    let P0 : PrimeSpectrum L := ⟨⊥, Ideal.isPrime_bot⟩
    let P1 : PrimeSpectrum L := ⟨Ideal.map (algebraMap B L) q1,
      IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl L q1 hq1
        (Set.disjoint_left.mpr fun z hz hzP => hz (hq1_le_P hzP))⟩
    let P2 : PrimeSpectrum L := ⟨maximalIdeal L, (IsLocalRing.maximalIdeal.isMaximal L).isPrime⟩
    have hP01 : P0 < P1 := by
      change (⊥ : Ideal L) < Ideal.map (algebraMap B L) q1
      rw [bot_lt_iff_ne_bot]
      intro hbotL
      obtain ⟨z, hz, hz0⟩ : ∃ z ∈ q1, z ≠ 0 := by
        by_contra h
        push Not at h
        exact hbot.ne' (le_antisymm (fun z hz => Ideal.mem_bot.mpr (h z hz)) bot_le)
      have hmem : algebraMap B L z ∈ (⊥ : Ideal L) :=
        hbotL ▸ Ideal.mem_map_of_mem _ hz
      rw [Ideal.mem_bot] at hmem
      have h0 : z = 0 :=
        IsLocalization.injective L
          (le_nonZeroDivisors_of_noZeroDivisors (fun h0 => (Ideal.mem_primeCompl_iff.mp h0) (Ideal.zero_mem P)))
          (hmem.trans (map_zero _).symm)
      exact hz0 h0
    have hP12 : P1 < P2 := by
      change Ideal.map (algebraMap B L) q1 < maximalIdeal L
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      refine lt_of_le_of_ne (Ideal.map_mono hq1_le_P) ?_
      intro heq
      have hcomap : (Ideal.map (algebraMap B L) q1).under B =
          (Ideal.map (algebraMap B L) P).under B := by rw [heq]
      rw [IsLocalization.under_map_of_isPrime_disjoint P.primeCompl L hq1
            (Set.disjoint_left.mpr fun z hz hzP => hz (hq1_le_P hzP)),
          IsLocalization.under_map_of_isPrime_disjoint P.primeCompl L ‹P.IsPrime›
            (Set.disjoint_left.mpr fun z hz hzP => hz hzP)] at hcomap
      exact hq1_lt.ne hcomap
    let ser : LTSeries (PrimeSpectrum L) := ⟨2, ![P0, P1, P2], by
      intro i
      fin_cases i
      · exact hP01
      · exact hP12⟩
    calc (2 : WithBot ℕ∞)
        = (ser.length : WithBot ℕ∞) := by simp [ser]
      _ ≤ Order.krullDim (PrimeSpectrum L) :=
          le_iSup (fun s : LTSeries (PrimeSpectrum L) => (s.length : WithBot ℕ∞)) ser
  exact hle2.trans hge2

noncomputable abbrev q1 : Ideal A := Ideal.span {Polynomial.C π}

lemma q1_isPrime : q1.IsPrime := by
  have hker : RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk (maximalIdeal R))) = q1 := by
    ext f
    simp only [RingHom.mem_ker, Polynomial.ext_iff, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map, Polynomial.coeff_zero,
      Ideal.Quotient.eq_zero_iff_mem, ← span_π_eq_maximalIdeal, Ideal.mem_span_singleton, q1]
    constructor
    · intro hf
      have hdvd : ∀ n, π ∣ f.coeff n := hf
      choose c hc using hdvd
      refine ⟨∑ n ∈ f.support, Polynomial.monomial n (c n), ?_⟩
      ext k
      simp only [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hk : k ∈ f.support
      · rw [Finset.sum_eq_single k]
        · simp [hc k]
        · intro b _ hbk; simp [hbk]
        · intro h; exact absurd hk h
      · rw [Finset.sum_eq_zero]
        · simp only [mul_zero]
          exact (Polynomial.notMem_support_iff.mp hk)
        · intro b hb
          have hbk : b ≠ k := fun h => hk (h ▸ hb)
          simp [hbk]
    · rintro ⟨g, rfl⟩ n
      simp
  rw [← hker]
  exact RingHom.ker_isPrime _

lemma bot_lt_q1 : (⊥ : Ideal A) < q1 := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  have hmem : Polynomial.C π ∈ (⊥ : Ideal A) := hbot ▸ Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_bot, Polynomial.C_eq_zero] at hmem
  have hπ0 : π ≠ 0 := by
    intro h0
    have hbotR : maximalIdeal R = ⊥ := by rw [← span_π_eq_maximalIdeal, h0, Ideal.span_singleton_zero]
    exact IsDiscreteValuationRing.not_a_field R hbotR
  exact hπ0 hmem

lemma q1_lt_p : q1 < p := by
  have hq1_le_p : q1 ≤ p := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (by simp)
  refine lt_of_le_of_ne hq1_le_p ?_
  intro heq
  have hX : Polynomial.X ∈ q1 := heq ▸ Ideal.subset_span (by simp)
  rw [Ideal.mem_span_singleton] at hX
  obtain ⟨g, hg⟩ := hX
  have h1 := congr_arg (fun f => f.coeff 1) hg
  simp only [Polynomial.coeff_X_one, Polynomial.coeff_C_mul] at h1
  have hunit : IsUnit π := isUnit_iff_exists_inv.mpr ⟨g.coeff 1, h1.symm⟩
  have hmem : π ∈ maximalIdeal R := by rw [← span_π_eq_maximalIdeal]; exact Ideal.subset_span (Set.mem_singleton _)
  exact IsLocalRing.notMem_maximalIdeal.mpr hunit hmem

abbrev L := Localization.AtPrime p

/-! ### Case 1: 1 + π has a square root in CompletedAt p, not in PowerSeries R -/

noncomputable def sqrtCoeff : ℕ → ℂ
  | 0 => 1
  | 1 => 1 / 2
  | n + 2 => - (∑ k : Fin (n + 1), sqrtCoeff (k.1 + 1) * sqrtCoeff (n + 1 - k.1)) / 2
termination_by n => n
decreasing_by all_goals omega

lemma sqrtCoeff_conv (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), sqrtCoeff k * sqrtCoeff (m - k) =
      if m = 0 then 1 else if m = 1 then 1 else 0 := by
  rcases m with _ | _ | n
  · simp [sqrtCoeff]
  · simp [sqrtCoeff, Finset.sum_range_succ]; ring
  · simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hsplit : ∑ k ∈ Finset.range (n + 1), sqrtCoeff (k + 1) * sqrtCoeff (n + 2 - (k + 1)) =
        ∑ k : Fin (n + 1), sqrtCoeff (k.1 + 1) * sqrtCoeff (n + 1 - k.1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : n + 2 - (k.1 + 1) = n + 1 - k.1 := by omega
      rw [this]
    rw [hsplit]
    simp only [Nat.sub_self, Nat.sub_zero]
    rw [sqrtCoeff, sqrtCoeff]
    ring

lemma no_sqrt_one_add_π_in_R : ¬ ∃ r : R, r ^ 2 = 1 + π := by
  rintro ⟨r, hr⟩
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective p0.primeCompl r
  have hs0 : s.1 ≠ 0 := by
    intro h0
    apply s.2
    rw [h0]
    exact Ideal.zero_mem p0
  have hmul : f ^ 2 = (1 + Polynomial.X) * s.1 ^ 2 := by
    have hspec : IsLocalization.mk' R f s * algebraMap R0 R s.1 = algebraMap R0 R f :=
      IsLocalization.mk'_spec R f s
    have hEq : algebraMap R0 R (f ^ 2) = algebraMap R0 R ((1 + Polynomial.X) * s.1 ^ 2) := by
      calc algebraMap R0 R (f ^ 2)
          = (algebraMap R0 R f) ^ 2 := map_pow _ _ _
        _ = (IsLocalization.mk' R f s * algebraMap R0 R s.1) ^ 2 := by rw [hspec]
        _ = (IsLocalization.mk' R f s) ^ 2 * (algebraMap R0 R s.1) ^ 2 := mul_pow _ _ _
        _ = (1 + π) * (algebraMap R0 R s.1) ^ 2 := by rw [hr]
        _ = algebraMap R0 R (1 + Polynomial.X) * algebraMap R0 R (s.1 ^ 2) := by simp [π]
        _ = algebraMap R0 R ((1 + Polynomial.X) * s.1 ^ 2) := (map_mul _ _ _).symm
    exact IsLocalization.injective R
      (le_nonZeroDivisors_of_noZeroDivisors (fun h0 => (Ideal.mem_primeCompl_iff.mp h0) (Ideal.zero_mem p0))) hEq
  have hf0 : f ≠ 0 := by
    intro hf
    rw [hf, zero_pow (by norm_num)] at hmul
    have h1X : (1 + Polynomial.X : R0) ≠ 0 := by
      intro h
      have := congr_arg (Polynomial.eval 0) h
      simp at this
    exact mul_ne_zero h1X (pow_ne_zero 2 hs0) hmul.symm
  have hdeg := congr_arg Polynomial.natDegree hmul
  have h1X_deg : (1 + Polynomial.X : R0).natDegree = 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_X_add_C 1
  have h1X_ne : (1 + Polynomial.X : R0) ≠ 0 := by
    intro h
    have := congr_arg (Polynomial.eval 0) h
    simp at this
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul h1X_ne (pow_ne_zero 2 hs0),
      h1X_deg, Polynomial.natDegree_pow] at hdeg
  omega

/-! ### Case 2: π' is not a product of two non-units in CompletedAt p -/

lemma not_mem_maximalIdeal_sq_π : algebraMap R L π ∉ (maximalIdeal L) ^ 2 := by
  let I2 : Ideal R0 := Ideal.span {Polynomial.X ^ 2}
  let Q2 := R0 ⧸ I2
  let mk2 : R0 →+* Q2 := Ideal.Quotient.mk I2
  have hunit0 : ∀ f : R0, f ∉ p0 → IsUnit (mk2 f) := by
    intro f hf
    let c := f.coeff 0
    have hc : c ≠ 0 := by
      intro h0
      apply hf
      rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
      exact h0
    have hX : Polynomial.X ∣ f - Polynomial.C c := by
      rw [Polynomial.X_dvd_iff]; simp [c]
    obtain ⟨g, hg⟩ := hX
    have hfeq : f = Polynomial.C c + Polynomial.X * g := by
      calc f = Polynomial.C c + (f - Polynomial.C c) := by ring
        _ = Polynomial.C c + Polynomial.X * g := by rw [hg]
    refine isUnit_iff_exists_inv.mpr
      ⟨mk2 (Polynomial.C c⁻¹ - Polynomial.C (c⁻¹ ^ 2) * Polynomial.X * g), ?_⟩
    rw [← map_mul, hfeq]
    have hdiff : (Polynomial.C c + Polynomial.X * g) *
        (Polynomial.C c⁻¹ - Polynomial.C (c⁻¹ ^ 2) * Polynomial.X * g) - 1 =
        - (Polynomial.C (c⁻¹ ^ 2) * g ^ 2) * Polynomial.X ^ 2 := by
      have hinv : Polynomial.C c * Polynomial.C c⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hc, map_one]
      have hinv2 : Polynomial.C c * Polynomial.C (c⁻¹ ^ 2) =
          Polynomial.C c⁻¹ := by
        rw [← map_mul]; congr 1; field_simp
      calc (Polynomial.C c + Polynomial.X * g) *
            (Polynomial.C c⁻¹ - Polynomial.C (c⁻¹ ^ 2) * Polynomial.X * g) - 1
          = (Polynomial.C c * Polynomial.C c⁻¹ - 1) +
            (Polynomial.C c⁻¹ - Polynomial.C c * Polynomial.C (c⁻¹ ^ 2)) *
              Polynomial.X * g -
            Polynomial.C (c⁻¹ ^ 2) * g ^ 2 * Polynomial.X ^ 2 := by ring
        _ = - (Polynomial.C (c⁻¹ ^ 2) * g ^ 2) * Polynomial.X ^ 2 := by
            rw [hinv, hinv2]; ring
    rw [← sub_eq_zero, ← map_one mk2, ← map_sub, hdiff, map_mul]
    have hX2 : mk2 (Polynomial.X ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hX2, mul_zero]
  let qR : R →+* Q2 := IsLocalization.lift (M := p0.primeCompl) (g := mk2) (fun y => hunit0 y.1 y.2)
  let qA : A →+* Q2 := Polynomial.eval₂RingHom qR 0
  have hunitA : ∀ f : A, f ∉ p → IsUnit (qA f) := by
    intro f hf
    have h0 : f.coeff 0 ∉ maximalIdeal R := by
      intro hmem
      apply hf
      rw [← ker_evA, RingHom.mem_ker, evA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_at_zero]
      rw [← ker_evR, RingHom.mem_ker] at hmem
      exact hmem
    have hunitR : IsUnit (f.coeff 0) := by
      rw [IsLocalRing.notMem_maximalIdeal] at h0
      exact h0
    simp only [qA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_at_zero]
    exact hunitR.map qR
  let qL : L →+* Q2 := IsLocalization.lift (M := p.primeCompl) (g := qA) (fun y => hunitA y.1 y.2)
  have hmax_le : Ideal.map qL (maximalIdeal L) ≤ Ideal.span {mk2 Polynomial.X} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    have hf : f ∈ p := by
      by_contra hfn
      have hu : IsUnit (IsLocalization.mk' L f s) := by
        let f' : p.primeCompl := ⟨f, hfn⟩
        refine isUnit_iff_exists_inv.mpr ⟨IsLocalization.mk' L s.1 f', ?_⟩
        rw [← IsLocalization.mk'_mul, mul_comm f s.1]
        exact IsLocalization.mk'_self L (s * f').2
      exact IsLocalRing.notMem_maximalIdeal.mpr hu hx
    have hqA_mem : qA f ∈ Ideal.span {mk2 Polynomial.X} := by
      have hle : p ≤ Ideal.comap qA (Ideal.span {mk2 Polynomial.X}) := by
        rw [Ideal.span_le]
        rintro y (rfl | rfl)
        · change qA (Polynomial.C π) ∈ Ideal.span {mk2 Polynomial.X}
          have h1 : qA (Polynomial.C π) = mk2 Polynomial.X := by
            simp [qA, qR, π]
          rw [h1]
          exact Ideal.subset_span (Set.mem_singleton _)
        · change qA Polynomial.X ∈ Ideal.span {mk2 Polynomial.X}
          have h1 : qA Polynomial.X = 0 := by simp [qA]
          rw [h1]
          exact Ideal.zero_mem _
      exact hle hf
    rw [Ideal.mem_comap]
    have hmul : qL (IsLocalization.mk' L f s) * qA s.1 = qA f := by
      have hs : qA s.1 = qL (algebraMap A L s.1) := (IsLocalization.lift_eq (g := qA) _ s.1).symm
      rw [hs, ← map_mul, IsLocalization.mk'_spec L f s, IsLocalization.lift_eq]
    obtain ⟨u, hu⟩ := hunitA s.1 s.2
    have hqL_eq : qL (IsLocalization.mk' L f s) = qA f * ↑u⁻¹ := by
      rw [← hmul, ← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [hqL_eq]
    exact Ideal.mul_mem_right _ _ hqA_mem
  intro hmem
  have hqL_zero : qL (algebraMap R L π) = 0 := by
    have h1 : qL (algebraMap R L π) ∈ Ideal.map qL ((maximalIdeal L) ^ 2) :=
      Ideal.mem_map_of_mem qL hmem
    rw [Ideal.map_pow] at h1
    have h2 : (Ideal.map qL (maximalIdeal L)) ^ 2 ≤ (Ideal.span {mk2 Polynomial.X}) ^ 2 :=
      Ideal.pow_right_mono hmax_le 2
    have h3 := h2 h1
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h3
    obtain ⟨c, hc⟩ := h3
    have hX2 : (mk2 Polynomial.X) ^ 2 = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hX2, zero_mul] at hc
    exact hc
  have hqL_π : qL (algebraMap R L π) = mk2 Polynomial.X := by
    have : algebraMap R L π = algebraMap A L (Polynomial.C π) := rfl
    rw [this, IsLocalization.lift_eq]
    simp [qA, qR, π]
  rw [hqL_π] at hqL_zero
  have hX_mem : (Polynomial.X : R0) ∈ I2 := Ideal.Quotient.eq_zero_iff_mem.mp hqL_zero
  rw [Ideal.mem_span_singleton] at hX_mem
  obtain ⟨g, hg⟩ := hX_mem
  have hg0 : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg; exact Polynomial.X_ne_zero hg
  have hdeg := congr_arg Polynomial.natDegree hg
  rw [Polynomial.natDegree_X, Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hg0,
      Polynomial.natDegree_pow, Polynomial.natDegree_X] at hdeg
  omega

lemma mk_adic_sqrt {M : Type} [CommRing M] [IsLocalRing M]
    (toM : ℂ →+* M) (xM : M) (hxM : xM ∈ IsLocalRing.maximalIdeal M) :
    ∃ u : AdicCompletion (IsLocalRing.maximalIdeal M) M,
      u ^ 2 = AdicCompletion.of (IsLocalRing.maximalIdeal M) M (1 + xM) := by
  let s : ℕ → M := fun n =>
    ∑ k ∈ Finset.range n, toM (sqrtCoeff k) * xM ^ k
  have hs_compat : AdicCompletion.IsAdicCauchy (IsLocalRing.maximalIdeal M) M s := by
    intro m n hmn
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    have hdiff : s m - s n = - ∑ k ∈ Finset.Ico m n, toM (sqrtCoeff k) * xM ^ k := by
      simp only [s]
      rw [← Finset.sum_range_add_sum_Ico _ hmn]
      ring
    rw [hdiff]
    refine Submodule.neg_mem _ (Ideal.sum_mem _ fun k hk => ?_)
    have hkm : m ≤ k := (Finset.mem_Ico.mp hk).1
    have hxk : xM ^ k ∈ (IsLocalRing.maximalIdeal M) ^ m := by
      rw [← Nat.add_sub_of_le hkm, pow_add]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hxM m)
    exact Ideal.mul_mem_left _ _ hxk
  let sc : AdicCompletion.AdicCauchySequence (IsLocalRing.maximalIdeal M) M := ⟨s, hs_compat⟩
  refine ⟨AdicCompletion.mkₐ (IsLocalRing.maximalIdeal M) sc, ?_⟩
  rw [← map_pow]
  ext n
  change Submodule.Quotient.mk (s n ^ 2) = Submodule.Quotient.mk (1 + xM)
  rw [Submodule.Quotient.eq, Ideal.smul_eq_mul, Ideal.mul_top]
  have hsq : (s n) ^ 2 = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      toM (sqrtCoeff i * sqrtCoeff j) * xM ^ (i + j) := by
    simp only [s, sq, Finset.sum_mul, Finset.mul_sum, map_mul, pow_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rcases n with _ | _ | n
  · simp
  · simp [s, sqrtCoeff]
    exact (IsLocalRing.mem_maximalIdeal xM).mp hxM
  · have hdiag : (s (n + 2)) ^ 2 =
        (∑ m ∈ Finset.range (n + 2),
          (∑ k ∈ Finset.range (m + 1),
            toM (sqrtCoeff k * sqrtCoeff (m - k))) * xM ^ m) +
        (∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
          if n + 2 ≤ i + j then
            toM (sqrtCoeff i * sqrtCoeff j) * xM ^ (i + j)
          else 0) := by
      rw [hsq]
      have h1 : ∀ i ∈ Finset.range (n + 2), ∀ j ∈ Finset.range (n + 2),
          toM (sqrtCoeff i * sqrtCoeff j) * xM ^ (i + j) =
          (if i + j < n + 2 then
            toM (sqrtCoeff i * sqrtCoeff j) * xM ^ (i + j)
          else 0) +
          (if n + 2 ≤ i + j then
            toM (sqrtCoeff i * sqrtCoeff j) * xM ^ (i + j)
          else 0) := by
        intro i _ j _
        by_cases h : i + j < n + 2
        · simp [h, Nat.not_le.mpr h]
        · simp [h, Nat.le_of_not_lt h]
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h1 i hi j hj]
      simp only [Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_product']
      have hbij : ∑ p ∈ (Finset.range (n + 2) ×ˢ Finset.range (n + 2)).filter (fun p => p.1 + p.2 < n + 2),
          toM (sqrtCoeff p.1 * sqrtCoeff p.2) * xM ^ (p.1 + p.2) =
          ∑ m ∈ Finset.range (n + 2),
            ∑ k ∈ Finset.range (m + 1),
              toM (sqrtCoeff k * sqrtCoeff (m - k)) * xM ^ m := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          simp only [Finset.mem_sigma, Finset.mem_range]
          omega
        · intro a _ b _ h
          simp only [Sigma.mk.inj_iff] at h
          obtain ⟨h1, h2⟩ := h
          have h2' : a.1 = b.1 := eq_of_heq h2
          ext <;> omega
        · intro ⟨m, k⟩ hmk
          simp only [Finset.mem_sigma, Finset.mem_range] at hmk
          refine ⟨(k, m - k), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
          · simp only [Sigma.mk.inj_iff]
            exact ⟨by omega, heq_of_eq rfl⟩
        · intro p _
          simp only [Nat.add_sub_cancel_left]
      rw [← Finset.sum_filter, hbij]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
    rw [hdiag]
    have hfirst : ∑ m ∈ Finset.range (n + 2),
        (∑ k ∈ Finset.range (m + 1),
          toM (sqrtCoeff k * sqrtCoeff (m - k))) * xM ^ m = 1 + xM := by
      have hconv : ∀ m, (∑ k ∈ Finset.range (m + 1),
          toM (sqrtCoeff k * sqrtCoeff (m - k))) * xM ^ m =
          if m = 0 then 1 else if m = 1 then xM else 0 := by
        intro m
        rw [← map_sum, sqrtCoeff_conv]
        rcases m with _ | _ | k <;> simp
      rw [Finset.sum_congr rfl fun m _ => hconv m]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp [add_comm]
    rw [hfirst, add_sub_cancel_left]
    refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
    split_ifs with h
    · have hxp : xM ^ (i + j) ∈ (IsLocalRing.maximalIdeal M) ^ (n + 2) := by
        have hpow : xM ^ (i + j) = xM ^ (n + 2) * xM ^ (i + j - (n + 2)) := by
          rw [← pow_add, Nat.add_sub_of_le h]
        rw [hpow]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hxM (n + 2))
      exact Ideal.mul_mem_left _ _ hxp
    · exact Ideal.zero_mem _

lemma mk_adic_sqrt_atPrime {R' B : Type} [CommRing R'] [CommRing B] [Algebra R' B]
    (P : Ideal B) [P.IsPrime]
    (toB : ℂ →+* B) (r : R') (hr : algebraMap R' B r ∈ P) :
    ∃ u : OMA.S_mo_319169.CompletedAt P,
      u ^ 2 = algebraMap R' (OMA.S_mo_319169.CompletedAt P) (1 + r) := by
  obtain ⟨u, hu⟩ := mk_adic_sqrt ((algebraMap B (Localization.AtPrime P)).comp toB)
    (algebraMap B (Localization.AtPrime P) (algebraMap R' B r))
    (by rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hr)
  refine ⟨u, hu.trans ?_⟩
  change AdicCompletion.of (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)
      (1 + algebraMap B (Localization.AtPrime P) (algebraMap R' B r)) =
    AdicCompletion.of (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)
      (algebraMap R' (Localization.AtPrime P) (1 + r))
  congr 1
  rw [map_add, map_one, IsScalarTower.algebraMap_apply R' B (Localization.AtPrime P)]

lemma mem_maximalIdeal_sq_of_mul_nonunits {R' B : Type} [CommRing R'] [CommRing B] [Algebra R' B]
    (P : Ideal B) [P.IsPrime]
    (a b : OMA.S_mo_319169.CompletedAt P) (r : R')
    (hab : a * b = algebraMap R' (OMA.S_mo_319169.CompletedAt P) r)
    (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) :
    algebraMap R' (Localization.AtPrime P) r ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ 2 := by
  let M := Localization.AtPrime P
  have hval1_zero : ∀ z : AdicCompletion (IsLocalRing.maximalIdeal M) M, ¬ IsUnit z → z.val 1 = 0 := by
    intro z hnu
    by_contra hz1
    apply hnu
    have hlift_unit : ∀ n : ℕ, ∃ y : M,
        Submodule.Quotient.mk (p := (IsLocalRing.maximalIdeal M) ^ n • ⊤) y = z.val n ∧
        IsUnit y := by
      intro n
      rcases n with _ | n
      · refine ⟨1, ?_, isUnit_one⟩
        have htop : ((IsLocalRing.maximalIdeal M) ^ 0 • (⊤ : Submodule M M)) = ⊤ := by simp
        obtain ⟨z0, hz0⟩ := Submodule.Quotient.mk_surjective _ (z.val 0)
        rw [← hz0, Submodule.Quotient.eq, htop]
        trivial
      · obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (z.val (n + 1))
        refine ⟨y, hy, ?_⟩
        by_contra hyu
        have hym : y ∈ IsLocalRing.maximalIdeal M := (IsLocalRing.mem_maximalIdeal y).mpr hyu
        apply hz1
        have h1n : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        have htr := z.property h1n
        rw [← hy] at htr
        rw [← htr]
        exact (Submodule.Quotient.mk_eq_zero _).mpr (by rw [pow_one, Ideal.smul_eq_mul, Ideal.mul_top]; exact hym)
    choose y hy hunit using hlift_unit
    let yInv : ℕ → M := fun n => ↑(hunit n).unit⁻¹
    have hyInv_mul : ∀ n, y n * yInv n = 1 := fun n => (hunit n).unit.mul_inv
    have hyInv_compat : AdicCompletion.IsAdicCauchy (IsLocalRing.maximalIdeal M) M yInv := by
      intro m n hmn
      have hdiff_y : y n - y m ∈ (IsLocalRing.maximalIdeal M) ^ m := by
        have htr := z.property hmn
        rw [← hy n, ← hy m] at htr
        change Submodule.Quotient.mk (p := (IsLocalRing.maximalIdeal M) ^ m • ⊤) (y n) =
          Submodule.Quotient.mk (p := (IsLocalRing.maximalIdeal M) ^ m • ⊤) (y m) at htr
        rw [Submodule.Quotient.eq, Ideal.smul_eq_mul, Ideal.mul_top] at htr
        exact htr
      rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
      have hEq : yInv m - yInv n = (yInv n * yInv m) * (y n - y m) := by
        have h1 : y n * yInv n = 1 := hyInv_mul n
        have h2 : y m * yInv m = 1 := hyInv_mul m
        calc yInv m - yInv n
            = (y n * yInv n) * yInv m - yInv n * (y m * yInv m) := by rw [h1, h2]; ring
          _ = (yInv n * yInv m) * (y n - y m) := by ring
      rw [hEq]
      exact Ideal.mul_mem_left _ _ hdiff_y
    let sc : AdicCompletion.AdicCauchySequence (IsLocalRing.maximalIdeal M) M := ⟨yInv, hyInv_compat⟩
    let zInv : AdicCompletion (IsLocalRing.maximalIdeal M) M :=
      AdicCompletion.mkₐ (IsLocalRing.maximalIdeal M) sc
    refine isUnit_iff_exists_inv.mpr ⟨zInv, ?_⟩
    ext n
    change (z * zInv).val n = (1 : AdicCompletion (IsLocalRing.maximalIdeal M) M).val n
    have hmul_val : (z * zInv).val n = Submodule.Quotient.mk (y n * yInv n) := by
      have hz_eq : z.val n = Submodule.Quotient.mk (y n) := (hy n).symm
      have hzInv_eq : zInv.val n = Submodule.Quotient.mk (yInv n) := rfl
      change (z.val n) * (zInv.val n) = _
      rw [hz_eq, hzInv_eq]
      rfl
    rw [hmul_val, hyInv_mul n]
    rfl
  have ha1 : a.val 1 = 0 := hval1_zero a ha
  have hb1 : b.val 1 = 0 := hval1_zero b hb
  obtain ⟨a2, ha2⟩ := Submodule.Quotient.mk_surjective _ (a.val 2)
  obtain ⟨b2, hb2⟩ := Submodule.Quotient.mk_surjective _ (b.val 2)
  have ha2_mem : a2 ∈ IsLocalRing.maximalIdeal M := by
    have htr := a.property (by norm_num : 1 ≤ 2)
    rw [← ha2, ha1] at htr
    have h0 := (Submodule.Quotient.mk_eq_zero _).mp htr
    rw [pow_one, Ideal.smul_eq_mul, Ideal.mul_top] at h0
    exact h0
  have hb2_mem : b2 ∈ IsLocalRing.maximalIdeal M := by
    have htr := b.property (by norm_num : 1 ≤ 2)
    rw [← hb2, hb1] at htr
    have h0 := (Submodule.Quotient.mk_eq_zero _).mp htr
    rw [pow_one, Ideal.smul_eq_mul, Ideal.mul_top] at h0
    exact h0
  have hab2_mem : a2 * b2 ∈ (IsLocalRing.maximalIdeal M) ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul ha2_mem hb2_mem
  have h2 := congr_arg (fun x => x.val 2) hab
  have h2lhs : (a * b).val 2 = Submodule.Quotient.mk (a2 * b2) := by
    change a.val 2 * b.val 2 = _
    rw [← ha2, ← hb2]
    rfl
  have h2rhs : (algebraMap R' (OMA.S_mo_319169.CompletedAt P) r).val 2 =
      Submodule.Quotient.mk (algebraMap R' M r) := rfl
  rw [h2lhs, h2rhs, Submodule.Quotient.eq, Ideal.smul_eq_mul, Ideal.mul_top] at h2
  have hEq : algebraMap R' M r = a2 * b2 - (a2 * b2 - algebraMap R' M r) := by ring
  rw [hEq]
  exact Ideal.sub_mem _ hab2_mem h2

lemma mem_maximalIdeal_sq_of_nodeModel {R' B : Type} [CommRing R'] [IsLocalRing R']
    [CommRing B] [Algebra R' B] (P : Ideal B) [P.IsPrime]
    (r : R') (evR' : R' →+* ℂ) (hevR' : evR' r = 0)
    (e : OMA.S_mo_319169.CompletedAt P ≃+* OMA.S_mo_319169.NodeModel R' r)
    (hcomm : e (algebraMap R' (OMA.S_mo_319169.CompletedAt P) r) =
      algebraMap R' (OMA.S_mo_319169.NodeModel R' r) r) :
    algebraMap R' (Localization.AtPrime P) r ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ 2 := by
  let I_node : Ideal (MvPowerSeries (Fin 2) R') :=
    Ideal.span {MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) -
      algebraMap R' (MvPowerSeries (Fin 2) R') r}
  let s : OMA.S_mo_319169.NodeModel R' r := Ideal.Quotient.mk I_node (MvPowerSeries.X 0)
  let t : OMA.S_mo_319169.NodeModel R' r := Ideal.Quotient.mk I_node (MvPowerSeries.X 1)
  have hst : s * t = algebraMap R' (OMA.S_mo_319169.NodeModel R' r) r := by
    change Ideal.Quotient.mk I_node (MvPowerSeries.X 0 * MvPowerSeries.X 1) =
      Ideal.Quotient.mk I_node (algebraMap R' (MvPowerSeries (Fin 2) R') r)
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  let evNode0 : MvPowerSeries (Fin 2) R' →+* ℂ := evR'.comp MvPowerSeries.constantCoeff
  have hevNode0_ker : I_node ≤ RingHom.ker evNode0 := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp only [evNode0, RingHom.comp_apply, map_sub, map_mul,
      MvPowerSeries.constantCoeff_X, map_zero, zero_mul, zero_sub, neg_eq_zero]
    have hcc : MvPowerSeries.constantCoeff (algebraMap R' (MvPowerSeries (Fin 2) R') r) = r :=
      MvPowerSeries.constantCoeff_C r
    rw [hcc]
    exact hevR'
  let evNode : OMA.S_mo_319169.NodeModel R' r →+* ℂ :=
    Ideal.Quotient.lift I_node evNode0 (fun x hx => RingHom.mem_ker.mp (hevNode0_ker hx))
  have hs_nu : ¬ IsUnit s := by
    intro hu
    have h1 := hu.map evNode
    have h0 : evNode s = 0 := by
      dsimp only [evNode, s]
      rw [Ideal.Quotient.lift_mk]
      simp [evNode0]
    rw [h0] at h1
    exact not_isUnit_zero h1
  have ht_nu : ¬ IsUnit t := by
    intro hu
    have h1 := hu.map evNode
    have h0 : evNode t = 0 := by
      dsimp only [evNode, t]
      rw [Ideal.Quotient.lift_mk]
      simp [evNode0]
    rw [h0] at h1
    exact not_isUnit_zero h1
  let a := e.symm s
  let b := e.symm t
  have hab : a * b = algebraMap R' (OMA.S_mo_319169.CompletedAt P) r := by
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hst, hcomm]
  have ha_nu : ¬ IsUnit a := fun hu => hs_nu (by simpa [a] using hu.map e.toRingHom)
  have hb_nu : ¬ IsUnit b := fun hu => ht_nu (by simpa [b] using hu.map e.toRingHom)
  exact mem_maximalIdeal_sq_of_mul_nonunits P a b r hab ha_nu hb_nu

lemma disproof_aux {R' B : Type} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [IsAlgClosed (IsLocalRing.ResidueField R')] [CommRing B] [Algebra R' B] [IsDomain B]
    [IsIntegrallyClosed B] [Algebra.FiniteType R' B] [Module.Flat R' B]
    (hdim : ringKrullDim B = 2)
    (hsemi : OMA.S_mo_319169.SemistableFiber (IsLocalRing.ResidueField R') (OMA.S_mo_319169.SpecialFiber R' B))
    (P : Ideal B) [P.IsMaximal]
    (hspecial : P.comap (algebraMap R' B) = IsLocalRing.maximalIdeal R')
    (hreg : IsRegularLocalRing (Localization.AtPrime P))
    (toB : ℂ →+* B) (π₀ : R') (hπ₀_span : Ideal.span {π₀} = IsLocalRing.maximalIdeal R')
    (hπ₀_mem : algebraMap R' B π₀ ∈ P)
    (hno_sqrt : ¬ ∃ r : R', r ^ 2 = 1 + π₀)
    (evR' : R' →+* ℂ) (hker_evR' : RingHom.ker evR' = IsLocalRing.maximalIdeal R')
    (hnot_sq : algebraMap R' (Localization.AtPrime P) π₀ ∉ (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ 2)
    (hmain : type_of% @OMA.S_mo_319169.main) : False := by
  have h := hmain R' B hdim hsemi P hspecial hreg
  rcases h with ⟨⟨e⟩⟩ | ⟨π', hπ', ⟨e⟩⟩
  · apply hno_sqrt
    obtain ⟨u, hu2⟩ := mk_adic_sqrt_atPrime (R' := R') (B := B) P toB π₀ hπ₀_mem
    refine ⟨PowerSeries.constantCoeff (e u), ?_⟩
    rw [← map_pow, ← map_pow, hu2, AlgEquiv.commutes]
    simp
  · have hπ'_ev : evR' π' = 0 := by
      have hπ'_mem : π' ∈ IsLocalRing.maximalIdeal R' := by
        rw [← hπ']; exact Ideal.subset_span (Set.mem_singleton _)
      rw [← hker_evR', RingHom.mem_ker] at hπ'_mem
      exact hπ'_mem
    have hπ'_mem_sq := mem_maximalIdeal_sq_of_nodeModel (R' := R') (B := B) P π'
      evR' hπ'_ev e.toRingEquiv (e.commutes π')
    have hπ_dvd : π' ∣ π₀ := by
      rw [← Ideal.mem_span_singleton, hπ', ← hπ₀_span]
      exact Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨r, hr⟩ := hπ_dvd
    apply hnot_sq
    rw [hr, map_mul]
    exact Ideal.mul_mem_right _ _ hπ'_mem_sq

end OMA.Mo319169

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319169.main) := by
  intro hmain
  exact OMA.Mo319169.disproof_aux
    (R' := OMA.Mo319169.R) (B := OMA.Mo319169.A)
    OMA.Mo319169.ringKrullDim_A
    OMA.Mo319169.semistable_specialFiber
    OMA.Mo319169.p
    OMA.Mo319169.p_comap
    (OMA.Mo319169.isRegularLocalRing_of_span_two OMA.Mo319169.p (Polynomial.C OMA.Mo319169.π)
      Polynomial.X rfl OMA.Mo319169.q1 OMA.Mo319169.q1_isPrime OMA.Mo319169.bot_lt_q1
      OMA.Mo319169.q1_lt_p)
    ((algebraMap OMA.Mo319169.R OMA.Mo319169.A).comp
      ((algebraMap OMA.Mo319169.R0 OMA.Mo319169.R).comp Polynomial.C))
    OMA.Mo319169.π
    OMA.Mo319169.span_π_eq_maximalIdeal
    (by rw [Polynomial.algebraMap_eq]; exact Ideal.subset_span (Set.mem_insert _ _))
    OMA.Mo319169.no_sqrt_one_add_π_in_R
    OMA.Mo319169.evR
    OMA.Mo319169.ker_evR
    OMA.Mo319169.not_mem_maximalIdeal_sq_π
    hmain
