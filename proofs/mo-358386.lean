import OMAStatements.S_mo_358386
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_358386
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing


theorem pSpec_val_p (p : ℕ) [hp : Fact p.Prime] :
    (pSpec p).valuation ℚ (p : ℚ) = WithZero.exp (-1 : ℤ) := by
  change (pSpec p).valuation ℚ (algebraMap ℤ ℚ (p : ℤ)) = _
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    (pSpec p).intValuation_eq_exp_neg_multiplicity (Int.natCast_ne_zero.mpr hp.out.ne_zero)]
  have hmul : multiplicity (pSpec p).asIdeal (Ideal.span {(p : ℤ)}) = 1 := by
    change multiplicity (pIdeal p) (pIdeal p) = 1
    exact multiplicity_self
  rw [hmul]; rfl

theorem val_p_K (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [hv : v.asIdeal.LiesOver (pIdeal p)] :
    v.valuation K (p : K) = WithZero.exp (-1 : ℤ) ^ ((pSpec p).asIdeal.ramificationIdx' v.asIdeal) := by
  have : v.asIdeal.LiesOver (pSpec p).asIdeal := hv
  have := HeightOneSpectrum.valuation_liesOver (A := ℤ) (K := ℚ) K (B := 𝓞 K) (pSpec p) v (p : ℚ)
  rw [pSpec_val_p, map_natCast] at this
  exact this.symm

theorem norm_p (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [hv : v.asIdeal.LiesOver (pIdeal p)] :
    ‖((p : ℕ) : v.adicCompletion K)‖ =
      ((Ideal.absNorm v.asIdeal : ℝ)) ^ (-((pSpec p).asIdeal.ramificationIdx' v.asIdeal : ℤ)) := by
  rw [← map_natCast (FinitePlace.embedding v) p, FinitePlace.norm_embedding', val_p_K]
  rw [← WithZero.exp_nsmul, WithZeroMulInt.toNNReal_neg_apply _ (WithZero.exp_ne_zero)]
  rw [WithZero.toAdd_unzero_eq_log, WithZero.log_exp]
  simp [zpow_neg, zpow_natCast]



theorem norm_p' (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [hv : v.asIdeal.LiesOver (pIdeal p)] :
    ‖((p : ℕ) : v.adicCompletion K)‖ =
      (p : ℝ) ^ (-((v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ : ℕ) : ℤ)) := by
  have : v.asIdeal.LiesOver (pSpec p).asIdeal := hv
  have hpne : (pSpec p).asIdeal ≠ ⊥ := (pSpec p).ne_bot
  have hN : Ideal.absNorm v.asIdeal = p ^ ((pSpec p).asIdeal.inertiaDeg' v.asIdeal) := by
    rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver v.asIdeal (pSpec p).asIdeal
      (pSpec p).isPrime hpne]
    congr 1
    change Ideal.absNorm (Ideal.span {(p : ℤ)}) = p
    rw [Ideal.absNorm_span_singleton]
    simp
  have he : (pSpec p).asIdeal.ramificationIdx' v.asIdeal = v.asIdeal.ramificationIdx ℤ :=
    Ideal.ramificationIdx'_eq_ramificationIdx' _ _ (by
      rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]
      exact hpne)
  have hf : (pSpec p).asIdeal.inertiaDeg' v.asIdeal = v.asIdeal.inertiaDeg ℤ :=
    Ideal.inertiaDeg'_eq_inertiaDeg _ _
  rw [norm_p, hN, he, hf]
  push_cast
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast
  ring



theorem conjHeightOne_liesOver (K : Type*) [Field K] [NumberField K] [IsCMField K] (p : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) [hv : v.asIdeal.LiesOver (pIdeal p)] :
    (conjHeightOne K v).asIdeal.LiesOver (pIdeal p) := by
  constructor
  rw [hv.over]
  ext z
  simp only [Ideal.mem_comap]
  change _ ↔ (conjIntEquiv K).symm (algebraMap ℤ (𝓞 K) z) ∈ v.asIdeal
  rw [eq_intCast, map_intCast]



theorem unique_over (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]
    (hK : Module.finrank ℚ K = 2)
    (v w : HeightOneSpectrum (𝓞 K)) [hv : v.asIdeal.LiesOver (pIdeal p)]
    [hw : w.asIdeal.LiesOver (pIdeal p)]
    (he : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2) : w = v := by
  by_contra hne
  have : (pIdeal p).IsPrime := (pSpec p).isPrime
  have : (pIdeal p).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K) (pIdeal p)
  rw [NumberField.RingOfIntegers.rank, hK] at hsum
  let a : (pIdeal p).primesOver (𝓞 K) := ⟨v.asIdeal, v.isPrime, hv⟩
  let b : (pIdeal p).primesOver (𝓞 K) := ⟨w.asIdeal, w.isPrime, hw⟩
  have hab : a ≠ b := by
    intro h
    apply hne
    exact (HeightOneSpectrum.ext_iff.mpr (congrArg Subtype.val h)).symm
  have hle := Finset.sum_le_sum_of_subset (f := fun q : (pIdeal p).primesOver (𝓞 K) =>
    q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (Finset.subset_univ {a, b})
  rw [Finset.sum_pair hab, hsum] at hle
  have := w.isPrime
  have hb1 : 0 < w.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ _
  have hb2 : 0 < w.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos _ _
  have : 0 < w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ := Nat.mul_pos hb1 hb2
  simp only [a, b] at hle
  omega



theorem localFinIdele_apply_self (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (u : (v.adicCompletion K)ˣ) : ((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) v = u.1 := by
  classical
  show (if h : v = v then h ▸ u.1 else 1) = u.1
  simp

theorem localFinIdele_apply_ne (K : Type*) [Field K] [NumberField K] (v w : HeightOneSpectrum (𝓞 K))
    (h : w ≠ v) (u : (v.adicCompletion K)ˣ) : ((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) w = 1 := by
  classical
  show (if h : w = v then h ▸ u.1 else 1) = 1
  simp [h]

theorem localFinIdele_apply_p (K : Type*) [Field K] [NumberField K] (p : ℕ)
    (v c : HeightOneSpectrum (𝓞 K)) (h : c = v)
    (u : (v.adicCompletion K)ˣ) (hu : u.1 = ((p : ℕ) : v.adicCompletion K)) :
    ((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) c = ((p : ℕ) : c.adicCompletion K) := by
  subst h
  rw [localFinIdele_apply_self, hu]

theorem ideleNorm_localIdele (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (u : (v.adicCompletion K)ˣ) : ideleNorm K (localIdele K v u) = ‖u.1‖ := by
  have hinf : ‖adeleFst K (localIdele K v u).1‖ = 1 := by
    rw [InfiniteAdeleRing.norm_def]
    refine Finset.prod_eq_one fun w _ => ?_
    change ‖((1 : (v.adicCompletion K)ˣ →* (InfiniteAdeleRing K)ˣ) u : InfiniteAdeleRing K) w‖ ^ w.mult = 1
    rw [MonoidHom.one_apply]
    change ‖(1 : w.Completion)‖ ^ w.mult = 1
    simp
  have hfin : ∏ᶠ w : HeightOneSpectrum (𝓞 K),
      ‖(adeleSnd K (localIdele K v u).1 w : w.adicCompletion K)‖ = ‖u.1‖ := by
    rw [finprod_eq_single _ v]
    · exact congrArg _ (localFinIdele_apply_self K v u)
    · intro w hw
      change ‖((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) w‖ = 1
      rw [localFinIdele_apply_ne K v w hw]
      simp
  change ‖adeleFst K (localIdele K v u).1‖ * _ = _
  rw [hinf, hfin, one_mul]

theorem ideleConj_local_p (K : Type*) [Field K] [NumberField K] [IsCMField K] (p : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) (hc : conjHeightOne K v = v)
    (u : (v.adicCompletion K)ˣ) (hu : u.1 = ((p : ℕ) : v.adicCompletion K)) :
    ideleConj K (localIdele K v u) = localIdele K v u := by
  apply Units.ext
  apply Prod.ext
  · change infAdeleConj K ((1 : (v.adicCompletion K)ˣ →* (InfiniteAdeleRing K)ˣ) u).1 =
      ((1 : (v.adicCompletion K)ˣ →* (InfiniteAdeleRing K)ˣ) u).1
    rw [MonoidHom.one_apply, Units.val_one, map_one]
  · change finAdeleConj K ((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) =
      ((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K])
    apply RestrictedProduct.ext
    intro w
    change adicConj K w (((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) (conjHeightOne K w)) =
      ((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) w
    by_cases hw : w = v
    · subst hw
      rw [localFinIdele_apply_p K p w _ hc u hu, map_natCast, localFinIdele_apply_self, hu]
    · have hcw : conjHeightOne K w ≠ v := by
        intro h
        apply hw
        apply (conjHeightOne K).injective
        rw [h, hc]
      rw [localFinIdele_apply_ne K v _ hcw, map_one, localFinIdele_apply_ne K v w hw]



theorem localUnit_val (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (pIdeal p)] :
    (localUnitsMap p v (ratLocalUnit p)).1 = ((p : ℕ) : v.adicCompletion K) := by
  change localRingHom p v ((p : ℕ) : (pSpec p).adicCompletion ℚ) = _
  rw [map_natCast]

theorem sq_value (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (hK : Module.finrank ℚ K = 2) (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [hv : v.asIdeal.LiesOver (pIdeal p)]
    (he : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2)
    (χ : 𝔸[K]ˣ →* ℂˣ) (hχ : IsGloballySelfDual K χ) :
    ((localComp K χ v (localUnitsMap p v (ratLocalUnit p)) : ℂˣ) : ℂ) ^ 2 =
      (p : ℂ) ^ (-2 : ℤ) := by
  have : (conjHeightOne K v).asIdeal.LiesOver (pIdeal p) := conjHeightOne_liesOver K p v
  have hc : conjHeightOne K v = v := unique_over K p hK v _ he
  set u := localUnitsMap p v (ratLocalUnit p) with hu_def
  have hu : u.1 = ((p : ℕ) : v.adicCompletion K) := localUnit_val K p v
  have key := hχ (localIdele K v u)
  rw [ideleConj_local_p K p v hc u hu, ideleNorm_localIdele, hu, norm_p', he, map_mul] at key
  simp only [localComp, MonoidHom.comp_apply]
  rw [sq, ← Units.val_mul, key]
  push_cast
  rfl

theorem part2 (K : Type) [Field K] [NumberField K] [IsCMField K]
    (hK : Module.finrank ℚ K = 2) (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [hv : v.asIdeal.LiesOver (pIdeal p)]
    (he : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2)
    (χ : 𝔸[K]ˣ →* ℂˣ) (hχ : IsGloballySelfDual K χ) :
    ((localComp K χ v (localUnitsMap p v (ratLocalUnit p)) : ℂˣ) : ℂ) ^ 2 =
        (p : ℂ) ^ (-2 : ℤ) ∧
      ¬ RestrictsToQuadraticChar p v (localComp K χ v) := by
  have hsq := sq_value K hK p v he χ hχ
  refine ⟨hsq, ?_⟩
  rintro ⟨η, hη1, hη2⟩
  rw [hη2] at hsq
  have h1 : ((η (ratLocalUnit p) : ℂˣ) : ℂ) ^ 2 = 1 := by
    rcases hη1 (ratLocalUnit p) with h | h <;> rw [h] <;> norm_num
  rw [h1] at hsq
  have h2 : (p : ℂ) ^ 2 = 1 := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [zpow_neg, eq_comm, inv_eq_one] at hsq
    exact_mod_cast hsq
  have h3 : p ^ 2 = 1 := by exact_mod_cast h2
  have := hp.out.two_le
  nlinarith



theorem ideleNorm_principal (K : Type*) [Field K] [NumberField K] (a : Kˣ) :
    ideleNorm K (principalIdele K a) = 1 := by
  have hinf : ‖adeleFst K (principalIdele K a).1‖ = ∏ w : InfinitePlace K, w (a : K) ^ w.mult := by
    rw [InfiniteAdeleRing.norm_def]
    refine Finset.prod_congr rfl fun w _ => ?_
    change ‖((algebraMap K 𝔸[K] (a : K)).1 w)‖ ^ w.mult = _
    rw [AdeleRing.algebraMap_fst_apply]
    congr 1
    exact InfinitePlace.Completion.norm_coe _ _
  have hfin : ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      ‖(adeleSnd K (principalIdele K a).1 v : v.adicCompletion K)‖ =
      ∏ᶠ w : FinitePlace K, w (a : K) := by
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun v => ?_
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
    change ‖((algebraMap K 𝔸[K] (a : K)).2 v)‖ = _
    rw [AdeleRing.algebraMap_snd_apply]
    rfl
  change ‖adeleFst K (principalIdele K a).1‖ * _ = _
  rw [hinf, hfin]
  exact prod_abs_eq_one a.ne_zero



theorem valuation_conjHeightOne' (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (conjHeightOne K v).valuation K x = v.valuation K (conjRingEquiv K x) := by
  have hint : ∀ r : 𝓞 K,
      (conjHeightOne K v).intValuation r = v.intValuation (conjIntEquiv K r) := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp
    · have hσr : conjIntEquiv K r ≠ 0 := by simp [hr]
      rw [(conjHeightOne K v).intValuation_eq_exp_neg_multiplicity hr,
        v.intValuation_eq_exp_neg_multiplicity hσr]
      have hdvd : ∀ n : ℕ,
          (conjHeightOne K v).asIdeal ^ n ∣ Ideal.span {r} ↔
            v.asIdeal ^ n ∣ Ideal.span {conjIntEquiv K r} := by
        intro n
        rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
          Ideal.span_singleton_le_iff_mem]
        have hmap : Ideal.map (conjIntEquiv K).toRingHom ((conjHeightOne K v).asIdeal ^ n) =
            v.asIdeal ^ n := by
          rw [Ideal.map_pow]
          congr 1
          change Ideal.map (conjIntEquiv K).toRingHom
            (v.asIdeal.comap (conjIntEquiv K).symm.toRingHom) = v.asIdeal
          have hsymm : (conjIntEquiv K).symm = conjIntEquiv K := by
            ext z
            dsimp only [conjIntEquiv]
            rw [NumberField.RingOfIntegers.mapRingEquiv_symm_apply,
              NumberField.RingOfIntegers.mapRingEquiv_apply]
            change (IsCMField.complexConj K).symm (z : K) = IsCMField.complexConj K (z : K)
            rw [AlgEquiv.symm_apply_eq]
            exact (IsCMField.complexConj_apply_apply K (z : K)).symm
          rw [hsymm]
          exact Ideal.map_comap_eq_self_of_equiv (conjIntEquiv K) v.asIdeal
        constructor
        · intro h
          rw [← hmap]
          exact Ideal.mem_map_of_mem _ h
        · intro h
          rw [← hmap] at h
          rcases (Ideal.mem_map_iff_of_surjective _ (conjIntEquiv K).surjective).mp h with
            ⟨y, hy, hyr⟩
          have : y = r := (conjIntEquiv K).injective hyr
          exact this ▸ hy
      have hfm₁ : FiniteMultiplicity (conjHeightOne K v).asIdeal (Ideal.span {r}) :=
        FiniteMultiplicity.of_prime_left (conjHeightOne K v).prime
          (Submodule.span_singleton_eq_bot.mp.mt hr)
      have hfm₂ : FiniteMultiplicity v.asIdeal (Ideal.span {conjIntEquiv K r}) :=
        FiniteMultiplicity.of_prime_left v.prime (Submodule.span_singleton_eq_bot.mp.mt hσr)
      rw [WithZero.exp_inj, neg_inj, Int.natCast_inj]
      exact le_antisymm
        (hfm₂.le_multiplicity_of_pow_dvd <| (hdvd _).mp (pow_multiplicity_dvd _ _))
        (hfm₁.le_multiplicity_of_pow_dvd <| (hdvd _).mpr (pow_multiplicity_dvd _ _))
  rcases IsFractionRing.div_surjective (𝓞 K) x with ⟨a, b, hb, rfl⟩
  rw [map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hint a, hint b]
  change v.intValuation (conjIntEquiv K a) / v.intValuation (conjIntEquiv K b) =
    v.valuation K (algebraMap (𝓞 K) K (conjIntEquiv K a) / algebraMap (𝓞 K) K (conjIntEquiv K b))
  rw [map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap]

theorem continuous_withValConj' (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) : Continuous (withValConj K v) := by
  let v' := conjHeightOne K v
  refine continuous_of_continuousAt_zero (withValConj K v) ?_
  rw [ContinuousAt, map_zero,
    (Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  obtain ⟨r, s, hr₀, hs₀, hr⟩ :=
    Valuation.restrict_exists_div_eq (Valued.v (R := WithVal (v.valuation K))) γ
  let r' : WithVal (v'.valuation K) := WithVal.toVal (v'.valuation K) (conjRingEquiv K r.ofVal)
  let s' : WithVal (v'.valuation K) := WithVal.toVal (v'.valuation K) (conjRingEquiv K s.ofVal)
  have hval_eq : ∀ y : WithVal (v'.valuation K), Valued.v (withValConj K v y) = Valued.v y := fun y =>
    (valuation_conjHeightOne' K v y.ofVal).symm
  have hr'_eq : Valued.v r' = Valued.v r := by
    change v'.valuation K (conjRingEquiv K r.ofVal) = v.valuation K r.ofVal
    rw [valuation_conjHeightOne' K v]
    exact congrArg (v.valuation K) (IsCMField.complexConj_apply_apply K r.ofVal)
  have hs'_eq : Valued.v s' = Valued.v s := by
    change v'.valuation K (conjRingEquiv K s.ofVal) = v.valuation K s.ofVal
    rw [valuation_conjHeightOne' K v]
    exact congrArg (v.valuation K) (IsCMField.complexConj_apply_apply K s.ofVal)
  have hr'₀ : Valued.v.restrict r' ≠ 0 := by
    refine (Valuation.restrict_pos_iff Valued.v r').mpr ?_ |>.ne'
    rw [hr'_eq]
    exact hr₀
  have hs'₀ : Valued.v.restrict s' ≠ 0 := by
    refine (Valuation.restrict_pos_iff Valued.v s').mpr ?_ |>.ne'
    rw [hs'_eq]
    exact hs₀
  refine ⟨Units.mk0 (Valued.v.restrict r' / Valued.v.restrict s') (div_ne_zero hr'₀ hs'₀), trivial, ?_⟩
  intro x hx
  simp only [Set.mem_ofPred_eq, Units.val_mk0] at hx ⊢
  rw [Valuation.restrict_lt_iff_lt_embedding] at hx ⊢
  rw [map_div₀, Valuation.embedding_restrict, Valuation.embedding_restrict] at hx
  rw [← hr, map_div₀, Valuation.embedding_restrict, Valuation.embedding_restrict]
  rwa [hval_eq, ← hr'_eq, ← hs'_eq]

theorem adicConj_continuous' (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) : Continuous (adicConj K v) :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K v).comp <|
    UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion K (conjHeightOne K v))

theorem adicConj_coe (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) (a : K) :
    adicConj K v (a : (conjHeightOne K v).adicCompletion K) =
      ((conjRingEquiv K a : K) : v.adicCompletion K) := by
  apply HeightOneSpectrum.adicCompletion.ext
  change UniformSpace.Completion.map (withValConj K v)
      ((WithVal.toVal ((conjHeightOne K v).valuation K) a) : ((conjHeightOne K v).valuation K).Completion) =
    (WithVal.toVal (v.valuation K) (conjRingEquiv K a) : (v.valuation K).Completion)
  rw [UniformSpace.Completion.map_coe
    (uniformContinuous_addMonoidHom_of_continuous (continuous_withValConj' K v))]
  rfl


theorem absNorm_conj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm (conjHeightOne K v).asIdeal = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_eq_index, Ideal.absNorm_eq_index]
  have h : (conjHeightOne K v).asIdeal.toAddSubgroup =
      v.asIdeal.toAddSubgroup.comap (conjIntEquiv K).symm.toRingHom.toAddMonoidHom := by
    ext x
    exact Iff.rfl
  rw [h]
  exact AddSubgroup.index_comap_of_surjective _ (conjIntEquiv K).symm.surjective

theorem toNNReal_congr (e1 e2 : NNReal) (h1 : e1 ≠ 0) (h2 : e2 ≠ 0) (x : WithZero (Multiplicative ℤ))
    (h : e1 = e2) : WithZeroMulInt.toNNReal h1 x = WithZeroMulInt.toNNReal h2 x := by
  subst h; rfl

theorem norm_adicConj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) (y : (conjHeightOne K v).adicCompletion K) :
    ‖adicConj K v y‖ = ‖y‖ := by
  let v' := conjHeightOne K v
  have hdense : DenseRange ((HeightOneSpectrum.adicCompletion.ofCompletion (K := K) (v := v')) ∘
      ((↑) : WithVal (v'.valuation K) → (v'.valuation K).Completion)) :=
    (HeightOneSpectrum.adicCompletion.ofCompletion_surjective K v').denseRange.comp
      UniformSpace.Completion.denseRange_coe
      (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K v')
  refine hdense.induction_on y ?_ ?_
  · exact isClosed_eq (Continuous.norm (adicConj_continuous' K v)) continuous_norm
  · intro a
    change ‖adicConj K v ((a.ofVal : K) : v'.adicCompletion K)‖ = ‖((a.ofVal : K) : v'.adicCompletion K)‖
    rw [adicConj_coe, FinitePlace.norm_def, FinitePlace.norm_def,
      HeightOneSpectrum.adicCompletion.valued_coe (K := K) (v := v),
      HeightOneSpectrum.adicCompletion.valued_coe (K := K) (v := v'),
      valuation_conjHeightOne' K v]
    congr 1
    apply toNNReal_congr
    rw [absNorm_conj]

theorem norm_infPlaceConj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (w : InfinitePlace K) (y : w.Completion) : ‖infPlaceConj K w y‖ = ‖y‖ := by
  let f : WithAbs w.1 →+* WithAbs w.1 := WithAbs.map w.1 w.1 (conjRingEquiv K).toRingHom
  have hiso : Isometry f := AddMonoidHomClass.isometry_of_norm f fun x => by
    simp only [f, WithAbs.norm_eq_apply_ofAbs, WithAbs.map_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, conjRingEquiv, RingEquiv.coe_mk]
    exact IsCMField.infinitePlace_complexConj K w x.ofAbs
  change ‖UniformSpace.Completion.map f (InfinitePlace.Completion.equiv w y)‖ =
    ‖InfinitePlace.Completion.equiv w y‖
  generalize InfinitePlace.Completion.equiv w y = z
  refine UniformSpace.Completion.induction_on z ?_ ?_
  · exact isClosed_eq (Continuous.norm UniformSpace.Completion.continuous_map) continuous_norm
  · intro a
    rw [UniformSpace.Completion.map_coe hiso.uniformContinuous,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact hiso.norm_map_of_map_zero (map_zero f) a


theorem ideleNorm_conj (K : Type*) [Field K] [NumberField K] [IsCMField K] (x : 𝔸[K]ˣ) :
    ideleNorm K (ideleConj K x) = ideleNorm K x := by
  have hinf : ‖adeleFst K (ideleConj K x).1‖ = ‖adeleFst K x.1‖ := by
    rw [InfiniteAdeleRing.norm_def, InfiniteAdeleRing.norm_def]
    refine Finset.prod_congr rfl fun w _ => ?_
    change ‖infPlaceConj K w (adeleFst K x.1 w)‖ ^ w.mult = _
    rw [norm_infPlaceConj]
  have hfin : ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      ‖(adeleSnd K (ideleConj K x).1 v : v.adicCompletion K)‖ =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(adeleSnd K x.1 v : v.adicCompletion K)‖ := by
    conv_rhs => rw [← finprod_comp_equiv (conjHeightOne K)]
    refine finprod_congr fun v => ?_
    change ‖adicConj K v (adeleSnd K x.1 (conjHeightOne K v))‖ = _
    rw [norm_adicConj]
  change ‖adeleFst K (ideleConj K x).1‖ * _ = ‖adeleFst K x.1‖ * _
  rw [hinf, hfin]



theorem norm_le_one_of_mem (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (a : v.adicCompletion K) (ha : a ∈ v.adicCompletionIntegers K) : ‖a‖ ≤ 1 := by
  rw [FinitePlace.norm_def]
  have h1 : Valued.v a ≤ 1 := ha
  have := (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mpr h1
  exact_mod_cast this

theorem finNorm_eq_one (K : Type*) [Field K] [NumberField K] (x : 𝔸[K]ˣ)
    (h1 : ∀ v, (adeleSnd K x.1 v : v.adicCompletion K) ∈ v.adicCompletionIntegers K)
    (h2 : ∀ v, (adeleSnd K (x⁻¹ : 𝔸[K]ˣ).1 v : v.adicCompletion K) ∈ v.adicCompletionIntegers K)
    (v : HeightOneSpectrum (𝓞 K)) : ‖(adeleSnd K x.1 v : v.adicCompletion K)‖ = 1 := by
  have hm : (adeleSnd K x.1 v : v.adicCompletion K) * (adeleSnd K (x⁻¹ : 𝔸[K]ˣ).1 v) = 1 := by
    change (adeleSnd K x.1 * adeleSnd K (x⁻¹ : 𝔸[K]ˣ).1) v = 1
    rw [← map_mul, Units.mul_inv, map_one]
    rfl
  have a1 := norm_le_one_of_mem K v _ (h1 v)
  have a2 := norm_le_one_of_mem K v _ (h2 v)
  have hn := congrArg norm hm
  rw [norm_mul, norm_one] at hn
  have := norm_nonneg (adeleSnd K x.1 v : v.adicCompletion K)
  have := norm_nonneg (adeleSnd K (x⁻¹ : 𝔸[K]ˣ).1 v : v.adicCompletion K)
  nlinarith

theorem ideleNorm_continuous (K : Type*) [Field K] [NumberField K] :
    Continuous (fun x : 𝔸[K]ˣ => ideleNorm K x) := by
  let S : Set 𝔸ᶠ[K] := {f | ∀ v, f.1 v ∈ v.adicCompletionIntegers K}
  have hS : IsOpen S := RestrictedProduct.isOpen_forall_mem
    (fun v => Valued.isOpen_valuationSubring _)
  have hsnd : Continuous (adeleSnd K) := continuous_snd
  have hfst : Continuous (adeleFst K) := continuous_fst
  let U : Set 𝔸[K]ˣ := {x | (x.1).2 ∈ S ∧ ((x⁻¹ : 𝔸[K]ˣ).1).2 ∈ S}
  have hU : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact hS.preimage (hsnd.comp (Units.continuous_val (M := 𝔸[K])))
    · exact hS.preimage (hsnd.comp (Units.continuous_coe_inv (M := 𝔸[K])))
  have hnorm : Continuous (fun a : InfiniteAdeleRing K => ‖a‖) := by
    have : (fun a : InfiniteAdeleRing K => ‖a‖) = fun a => ∏ w, ‖a w‖ ^ w.mult := by
      funext a; exact InfiniteAdeleRing.norm_def a
    rw [this]
    exact continuous_finsetProd _ fun w _ => ((continuous_apply w).norm).pow _
  have hg : Continuous (fun y : 𝔸[K]ˣ => ‖adeleFst K y.1‖) :=
    hnorm.comp (hfst.comp (Units.continuous_val (M := 𝔸[K])))
  have hNU : ∀ y ∈ U, ideleNorm K y = ‖adeleFst K y.1‖ := by
    intro y hy
    change ‖adeleFst K y.1‖ * _ = _
    rw [finprod_eq_one_of_forall_eq_one fun v => finNorm_eq_one K y hy.1 hy.2 v, mul_one]
  rw [continuous_iff_continuousAt]
  intro x0
  have hev : (fun x => ideleNorm K x) =ᶠ[nhds x0]
      (fun x => ideleNorm K x0 * ‖adeleFst K (x0⁻¹ * x).1‖) := by
    have hmem : (fun x : 𝔸[K]ˣ => x0⁻¹ * x) ⁻¹' U ∈ nhds x0 := by
      apply (hU.preimage (continuous_const.mul continuous_id)).mem_nhds
      change x0⁻¹ * x0 ∈ U
      rw [inv_mul_cancel]
      constructor <;> intro v <;> simp [S] <;> exact one_mem _
    filter_upwards [hmem] with x hx
    rw [← hNU _ hx, ← map_mul, mul_inv_cancel_left]
  refine ContinuousAt.congr ?_ hev.symm
  exact (continuous_const.mul (hg.comp (continuous_const.mul continuous_id))).continuousAt


theorem ideleNorm_nonneg (K : Type*) [Field K] [NumberField K] (x : 𝔸[K]ˣ) :
    0 ≤ ideleNorm K x := by
  change 0 ≤ ‖adeleFst K x.1‖ * _
  refine mul_nonneg ?_ (finprod_nonneg fun v => norm_nonneg _)
  rw [InfiniteAdeleRing.norm_def]
  exact Finset.prod_nonneg fun w _ => pow_nonneg (norm_nonneg _) _

theorem ideleNorm_pos (K : Type*) [Field K] [NumberField K] (x : 𝔸[K]ˣ) :
    0 < ideleNorm K x := by
  refine lt_of_le_of_ne (ideleNorm_nonneg K x) fun h => ?_
  have := congrArg (ideleNorm K) (mul_inv_cancel x)
  rw [map_mul, ← h, zero_mul, map_one] at this
  exact zero_ne_one this

noncomputable def chiHalf (K : Type*) [Field K] [NumberField K] : 𝔸[K]ˣ →* ℂˣ where
  toFun x := Units.mk0 (((ideleNorm K x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) (by
    have := Real.rpow_pos_of_pos (ideleNorm_pos K x) (1 / 2)
    exact_mod_cast this.ne')
  map_one' := by
    apply Units.ext
    simp only [Units.val_mk0, map_one, Real.one_rpow, Complex.ofReal_one, Units.val_one]
  map_mul' x y := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul, map_mul]
    rw [Real.mul_rpow (ideleNorm_nonneg K x) (ideleNorm_nonneg K y)]
    push_cast
    rfl

theorem chiHalf_val (K : Type*) [Field K] [NumberField K] (x : 𝔸[K]ˣ) :
    ((chiHalf K x : ℂˣ) : ℂ) = (((ideleNorm K x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := rfl

theorem chiHalf_continuous (K : Type*) [Field K] [NumberField K] : Continuous (chiHalf K) := by
  have hN := ideleNorm_continuous K
  have hr : Continuous (fun x : 𝔸[K]ˣ => (((ideleNorm K x) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hN.rpow_const fun _ => Or.inr (by norm_num))
  rw [Units.continuous_iff]
  refine ⟨hr, ?_⟩
  have : (fun x : 𝔸[K]ˣ => ((chiHalf K x)⁻¹ : ℂˣ).1) =
      fun x => (((ideleNorm K x⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    funext x
    rw [← map_inv]
    rfl
  rw [this]
  exact hr.comp continuous_inv

theorem chiHalf_selfDual (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    IsGloballySelfDual K (chiHalf K) := by
  intro x
  rw [chiHalf_val, map_mul, ideleNorm_conj]
  have h0 := ideleNorm_nonneg K x
  rw [Real.mul_rpow h0 h0, ← Real.rpow_add (ideleNorm_pos K x)]
  norm_num

theorem chiHalf_principal (K : Type*) [Field K] [NumberField K] (a : Kˣ) :
    chiHalf K (principalIdele K a) = 1 := by
  apply Units.ext
  rw [chiHalf_val, ideleNorm_principal]
  simp

theorem qi_prime [IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ)] :
    ∃ v : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)), ∃ _ : v.asIdeal.LiesOver (pIdeal 2),
      v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2 := by
  have hf2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ (CyclotomicField 4 ℚ) := by
    norm_num
    infer_instance
  have hpr : (pIdeal 2).IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨P, hPmax, hPl⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (CyclotomicField 4 ℚ)) (pIdeal 2)
  have hne : P ≠ ⊥ := by
    intro h
    have h2 : (2 : ℤ) ∈ pIdeal 2 := Ideal.subset_span (by simp)
    rw [hPl.over, h] at h2
    simp at h2
  refine ⟨⟨P, hPmax.isPrime, hne⟩, hPl, ?_⟩
  have hP : P.IsPrime := hPmax.isPrime
  have hPl' : P.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := hPl
  have e1 := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow 2 1 (K := CyclotomicField 4 ℚ) P
  have e2 := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime_pow 2 1 (K := CyclotomicField 4 ℚ) P
  change P.ramificationIdx ℤ * P.inertiaDeg ℤ = 2
  rw [e1, e2]
  norm_num

theorem half_value (v : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)))
    [v.asIdeal.LiesOver (pIdeal 2)]
    (he : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2) :
    ((localComp (CyclotomicField 4 ℚ) (chiHalf _) v (localUnitsMap 2 v (ratLocalUnit 2)) : ℂˣ) : ℂ) =
      (1 / 2 : ℂ) := by
  have hf2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [localComp, MonoidHom.comp_apply]
  rw [chiHalf_val, ideleNorm_localIdele, localUnit_val, norm_p', he]
  have h1 : ((2 : ℕ) : ℝ) ^ (-((2 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem solution_aux : type_of% @OMA.S_mo_358386.main := by
  refine ⟨?_, fun K _ _ _ hK p _ v _ he χ hχ => part2 K hK p v he χ hχ⟩
  have hcyc : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    @CyclotomicField.isCyclotomicExtension 4 _ ℚ _ ⟨by norm_num⟩
  have hcm : IsCMField (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) ⟨4, Set.mem_singleton 4, by norm_num⟩
  obtain ⟨v, hv, he⟩ := qi_prime
  have hval := half_value v he
  refine ⟨v, hv, chiHalf _, chiHalf_continuous _, chiHalf_principal _, chiHalf_selfDual _, hval, ?_⟩
  rintro ⟨η, h1, h2⟩
  rw [h2] at hval
  rcases h1 (ratLocalUnit 2) with h | h <;> rw [h] at hval <;> norm_num at hval

end OMA.S_mo_358386

theorem OMA.solution : type_of% @OMA.S_mo_358386.main := OMA.S_mo_358386.solution_aux
