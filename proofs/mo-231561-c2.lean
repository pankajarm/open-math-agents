import OMAStatements.S_mo_231561_c2
import Mathlib.Tactic

namespace OMAmo231561B

theorem idx2_mem {G : Type*} [Group G] (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (H : Subgroup G) (h : H.index = 2) (x : G) : x ∈ H ↔ ∃ k : ℤ, x = g ^ (2 * k) := by
  have hgn : g ∉ H := by
    intro hgH
    have : H = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro x
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
      exact H.zpow_mem hgH k
    rw [this, Subgroup.index_top] at h
    omega
  have hg2 : g ^ 2 ∈ H := Subgroup.sq_mem_of_index_two h g
  have hev : ∀ m : ℤ, g ^ (2 * m) ∈ H := by
    intro m
    have : g ^ (2 * m) = (g ^ 2) ^ m := by
      rw [zpow_mul, zpow_ofNat]
    rw [this]
    exact H.zpow_mem hg2 m
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
    rcases Int.even_or_odd' k with ⟨m, hm | hm⟩
    · exact ⟨m, by rw [hm]⟩
    · exfalso
      apply hgn
      have h1 : g = (g ^ (2 * m))⁻¹ * g ^ k := by
        rw [hm, zpow_add, zpow_one]; group
      rw [h1]
      exact H.mul_mem (H.inv_mem (hev m)) hx
  · rintro ⟨k, rfl⟩
    exact hev k

theorem idx2 {G : Type*} [Group G] [IsCyclic G] (H1 H2 : Subgroup G) (h1 : H1.index = 2)
    (h2 : H2.index = 2) : H1 = H2 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  ext x
  rw [idx2_mem g hg H1 h1, idx2_mem g hg H2 h2]

theorem chi4_cases (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    (q % 4 = 1 ∧ ZMod.χ₄ (q : ZMod 4) = 1) ∨ (q % 4 = 3 ∧ ZMod.χ₄ (q : ZMod 4) = -1) := by
  rcases hq.eq_two_or_odd with h | h
  · exact absurd h hq2
  · have : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases this with h4 | h4
    · exact Or.inl ⟨h4, ZMod.χ₄_nat_one_mod_four h4⟩
    · exact Or.inr ⟨h4, ZMod.χ₄_nat_three_mod_four h4⟩

theorem arith (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hsq : IsSquare (p : ZMod q)) :
    ∃ c m : ℤ, (2 * c - 1) ^ 2 - ZMod.χ₄ (q : ZMod 4) * (q : ℤ) = 4 * p * m ∧
      IsCoprime (2 * c - 1) (p : ℤ) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    have h8 : q % 8 = 1 ∨ q % 8 = 7 := by
      rw [← ZMod.exists_sq_eq_two_iff hq2]
      exact_mod_cast hsq
    refine ⟨0, ?_⟩
    rcases chi4_cases q hq hq2 with ⟨h4, hc⟩ | ⟨h4, hc⟩
    · rw [hc]
      have h81 : q % 8 = 1 := by omega
      refine ⟨-((q / 8 : ℕ) : ℤ), ?_, ?_⟩
      · have : (q : ℤ) = 8 * ((q / 8 : ℕ) : ℤ) + 1 := by omega
        push_cast at this ⊢
        linarith
      · exact ⟨-1, 0, by norm_num⟩
    · rw [hc]
      have h81 : q % 8 = 7 := by omega
      refine ⟨((q / 8 : ℕ) : ℤ) + 1, ?_, ?_⟩
      · have : (q : ℤ) = 8 * ((q / 8 : ℕ) : ℤ) + 7 := by omega
        push_cast at this ⊢
        linarith
      · exact ⟨-1, 0, by norm_num⟩
  · have hF : ringChar (ZMod q) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    have h1 := (FiniteField.isSquare_odd_prime_iff hF hp2).1 hsq
    rw [ZMod.card] at h1
    have h2 : IsSquare ((ZMod.χ₄ (q : ZMod 4) : ZMod p) * (q : ZMod p)) := by
      by_contra hcon
      exact h1 (quadraticChar_neg_one_iff_not_isSquare.2 hcon)
    obtain ⟨x, hx⟩ := h2
    set s : ℤ := ZMod.χ₄ (q : ZMod 4) * (q : ℤ) with hs
    have hs4 : s % 4 = 1 := by
      rcases chi4_cases q hq hq2 with ⟨h4, hc⟩ | ⟨h4, hc⟩
      · rw [hs, hc]; omega
      · rw [hs, hc]; omega
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    -- an odd lift y of x
    obtain ⟨y, hy, hyodd⟩ : ∃ y : ℤ, ((y : ℤ) : ZMod p) = x ∧ y % 2 = 1 := by
      by_cases hv : (x.val : ℤ) % 2 = 1
      · exact ⟨x.val, by simp, hv⟩
      · refine ⟨x.val + p, by simp, ?_⟩
        omega
    have hdvd : (p : ℤ) ∣ y ^ 2 - s := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hy, hs]
      push_cast
      rw [hx]; ring
    have h4dvd : (4 : ℤ) ∣ y ^ 2 - s := by
      have : y ^ 2 % 4 = 1 := by
        have : y % 4 = 1 ∨ y % 4 = 3 := by omega
        rcases this with h | h
        · rw [pow_two, Int.mul_emod, h]; rfl
        · rw [pow_two, Int.mul_emod, h]; rfl
      omega
    have hcop4 : IsCoprime (4 : ℤ) (p : ℤ) := by
      have : IsCoprime (2 : ℤ) (p : ℤ) := by
        refine ⟨-((p / 2 : ℕ) : ℤ), 1, ?_⟩
        have : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by omega
        linarith
      have h22 : (4 : ℤ) = 2 * 2 := by norm_num
      rw [h22]
      exact this.mul_left this
    obtain ⟨m, hm⟩ := hcop4.mul_dvd h4dvd hdvd
    refine ⟨(y + 1) / 2, m, ?_, ?_⟩
    · have : 2 * ((y + 1) / 2) - 1 = y := by omega
      rw [this, hm]
    · have : 2 * ((y + 1) / 2) - 1 = y := by omega
      rw [this]
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
      rw [isCoprime_comm, Prime.coprime_iff_not_dvd hpZ]
      intro hpy
      have : (p : ℤ) ∣ s := by
        have h3 : (p : ℤ) ∣ y ^ 2 := dvd_pow hpy (by norm_num)
        have := dvd_sub h3 hdvd
        simpa using this
      have hpq' : (p : ℤ) ∣ (q : ℤ) := by
        rcases chi4_cases q hq hq2 with ⟨h4, hc⟩ | ⟨h4, hc⟩
        · rw [hs, hc] at this; simpa using this
        · rw [hs, hc] at this; simpa using this
      have := (Nat.prime_dvd_prime_iff_eq hp hq).1 (Int.natCast_dvd_natCast.1 hpq')
      exact hpq this

theorem gauss (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (L : Type*) [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {q} ℚ L] :
    ∃ a : L, a ^ 2 = ((ZMod.χ₄ (q : ZMod 4) * (q : ℤ) : ℤ) : L) := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have hζ := IsCyclotomicExtension.zeta_spec q ℚ L
  have hψ := AddChar.zmodChar_primitive_of_primitive_root q hζ
  have hF : ringChar (ZMod q) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hinj : Function.Injective (Int.castRingHom L) := Int.cast_injective
  have hχ1 : (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom L) ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff hinj).2 (quadraticChar_ne_one hF)
  have hχ2 := (quadraticChar_isQuadratic (ZMod q)).comp (Int.castRingHom L)
  have h := gaussSum_sq hχ1 hχ2 hψ
  refine ⟨_, h.trans ?_⟩
  rw [MulChar.ringHomComp_apply, quadraticChar_neg_one hF, ZMod.card]
  simp

theorem nat_sq (p a b : ℕ) (hp : p.Prime) (h : a * b = p ^ 2) (ha : a ≠ 1) (hb : b ≠ 1) :
    a = p := by
  have hd : a ∣ p ^ 2 := ⟨b, h.symm⟩
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
  interval_cases i
  · simp at ha
  · simp
  · exfalso
    apply hb
    have hpos : 0 < p ^ 2 := pow_pos hp.pos 2
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [h, mul_one])

theorem split (K : Type*) [Field K] [NumberField K] (h2 : Module.finrank ℚ K = 2) (p : ℕ)
    (hp : p.Prime) (ω : NumberField.RingOfIntegers K) (c c' m : ℤ)
    (hmul : (ω - c) * (ω - c') = p * m) (hcop : IsCoprime (c - c') (p : ℤ))
    (hA : ¬ (p : NumberField.RingOfIntegers K) ∣ ω - c)
    (hB : ¬ (p : NumberField.RingOfIntegers K) ∣ ω - c') :
    OMA.S_mo_231561_c2.SplitsIn p K := by
  obtain ⟨u, v, huv⟩ := hcop
  have huv' : (u : NumberField.RingOfIntegers K) * (c - c') + v * p = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → NumberField.RingOfIntegers K) huv
  have hpP : (p : NumberField.RingOfIntegers K) ∈ Ideal.span {(p : NumberField.RingOfIntegers K), ω - c} :=
    Ideal.subset_span (by simp)
  have hAP : ω - c ∈ Ideal.span {(p : NumberField.RingOfIntegers K), ω - c} :=
    Ideal.subset_span (by simp)
  have hpQ : (p : NumberField.RingOfIntegers K) ∈ Ideal.span {(p : NumberField.RingOfIntegers K), ω - c'} :=
    Ideal.subset_span (by simp)
  have hBQ : ω - c' ∈ Ideal.span {(p : NumberField.RingOfIntegers K), ω - c'} :=
    Ideal.subset_span (by simp)
  have hPQ : Ideal.span {(p : NumberField.RingOfIntegers K)} =
      Ideal.span {(p : NumberField.RingOfIntegers K), ω - c} *
        Ideal.span {(p : NumberField.RingOfIntegers K), ω - c'} := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      have e : (p : NumberField.RingOfIntegers K) =
          u * ((p : NumberField.RingOfIntegers K) * (ω - c') - (ω - c) * p) + v * (p * p) := by
        linear_combination (-(p : NumberField.RingOfIntegers K)) * huv'
      have hmem : (u : NumberField.RingOfIntegers K) *
          ((p : NumberField.RingOfIntegers K) * (ω - c') - (ω - c) * p) + v * (p * p) ∈
          Ideal.span {(p : NumberField.RingOfIntegers K), ω - c} *
            Ideal.span {(p : NumberField.RingOfIntegers K), ω - c'} :=
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.mul_mem_mul hpP hBQ)
          (Ideal.mul_mem_mul hAP hpQ))) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hpP hpQ))
      convert hmem using 1
    · rw [Ideal.mul_le]
      intro r hr t ht
      obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.1 hr
      obtain ⟨z, w, rfl⟩ := Ideal.mem_span_pair.1 ht
      refine Ideal.mem_span_singleton'.2 ⟨x * z * p + x * w * (ω - c') + y * (ω - c) * z + y * w * m, ?_⟩
      linear_combination (-(y * w)) * hmul
  have hPtop : Ideal.span {(p : NumberField.RingOfIntegers K), ω - c} ≠ ⊤ := by
    intro h
    have h1 : (1 : NumberField.RingOfIntegers K) ∈
        Ideal.span {(p : NumberField.RingOfIntegers K), ω - c} := by rw [h]; trivial
    obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 h1
    apply hB
    exact ⟨x * (ω - c') + y * m, by linear_combination (-(ω - c')) * hxy + y * hmul⟩
  have hQtop : Ideal.span {(p : NumberField.RingOfIntegers K), ω - c'} ≠ ⊤ := by
    intro h
    have h1 : (1 : NumberField.RingOfIntegers K) ∈
        Ideal.span {(p : NumberField.RingOfIntegers K), ω - c'} := by rw [h]; trivial
    obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 h1
    apply hA
    exact ⟨x * (ω - c) + y * m, by linear_combination (-(ω - c)) * hxy + y * hmul⟩
  have hne : Ideal.span {(p : NumberField.RingOfIntegers K), ω - c} ≠
      Ideal.span {(p : NumberField.RingOfIntegers K), ω - c'} := by
    intro h
    apply hPtop
    rw [Ideal.eq_top_iff_one]
    have hBP : ω - c' ∈ Ideal.span {(p : NumberField.RingOfIntegers K), ω - c} := by
      rw [h]; exact hBQ
    have e : (1 : NumberField.RingOfIntegers K) = u * ((ω - c') - (ω - c)) + v * p := by
      linear_combination (-1 : NumberField.RingOfIntegers K) * huv'
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hBP hAP))
      (Ideal.mul_mem_left _ _ hpP)
  have hN : Ideal.absNorm (Ideal.span {(p : NumberField.RingOfIntegers K), ω - c}) *
      Ideal.absNorm (Ideal.span {(p : NumberField.RingOfIntegers K), ω - c'}) = p ^ 2 := by
    rw [← map_mul, ← hPQ, Ideal.absNorm_span_singleton]
    have e : (p : NumberField.RingOfIntegers K) =
        algebraMap ℤ (NumberField.RingOfIntegers K) (p : ℤ) := by simp
    rw [e, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, h2]
    simp [Int.natAbs_pow]
  have hNP := nat_sq p _ _ hp hN (fun h => hPtop (Ideal.absNorm_eq_one_iff.1 h))
    (fun h => hQtop (Ideal.absNorm_eq_one_iff.1 h))
  have hNQ := nat_sq p _ _ hp ((mul_comm _ _).trans hN)
    (fun h => hQtop (Ideal.absNorm_eq_one_iff.1 h)) (fun h => hPtop (Ideal.absNorm_eq_one_iff.1 h))
  refine ⟨_, _, ?_, ?_, hne, hPQ⟩
  · apply Ideal.isPrime_of_irreducible_absNorm
    rw [hNP]
    exact hp
  · apply Ideal.isPrime_of_irreducible_absNorm
    rw [hNQ]
    exact hp

theorem notdvd {L : Type*} [Field L] [Algebra ℚ L] (a : L) (τ : L ≃ₐ[ℚ] L) (hτ : τ a = -a)
    (y : L) (hy : IsIntegral ℤ y) (e : ℤ) (p : ℕ) (hp : p ≠ 0)
    (h : 1 + a - 2 * (e : L) = 2 * (p : L) * y) : (p : ℤ) ∣ 1 - 2 * e := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have h' : 1 - a - 2 * (e : L) = 2 * (p : L) * τ y := by
    have h0 := congrArg τ h
    simp only [map_sub, map_add, map_mul, map_one, map_intCast, map_natCast, map_ofNat, hτ] at h0
    linear_combination h0
  have hz : IsIntegral ℤ (y + τ y) := hy.add (map_isIntegral_int τ hy)
  have h3 : (p : L) * (y + τ y) = 1 - 2 * (e : L) := by linear_combination (-1 / 2 : L) * h + (-1 / 2 : L) * h'
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hp
  have hsum : y + τ y = algebraMap ℚ L (((1 - 2 * e : ℤ) : ℚ) / (p : ℚ)) := by
    rw [map_div₀, map_intCast, map_natCast, eq_div_iff hpL]
    push_cast
    linear_combination h3
  rw [hsum, isIntegral_algebraMap_iff (algebraMap ℚ L).injective] at hz
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz
  refine ⟨k, ?_⟩
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have hk' : ((1 - 2 * e : ℤ) : ℚ) = (p : ℚ) * k := by
    rw [eq_div_iff hpQ] at hk
    rw [← hk]; simp [mul_comm]
  exact_mod_cast hk'

end OMAmo231561B

theorem OMA.solution : type_of% @OMA.S_mo_231561_c2.main := by
  intro q _ hq2 L _ _ _
  have hq : q.Prime := Fact.out
  have : NumberField L := IsCyclotomicExtension.numberField {q} ℚ L
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {q} ℚ L
  obtain ⟨a, ha⟩ := OMAmo231561B.gauss q hq2 L
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  have hnsq : ∀ x : ℤ, Prime x → ¬ IsSquare x := by
    rintro x hx ⟨z, hz⟩
    have hzu : IsUnit z := by
      rcases hx.irreducible.isUnit_or_isUnit hz with h | h <;> exact h
    exact hx.not_isUnit (hz ▸ hzu.mul hzu)
  have hirr : ¬ IsSquare (((ZMod.χ₄ (q : ZMod 4) * (q : ℤ) : ℤ)) : ℚ) := by
    rw [Rat.isSquare_intCast_iff]
    rcases OMAmo231561B.chi4_cases q hq hq2 with ⟨h4, hc⟩ | ⟨h4, hc⟩
    · rw [hc, one_mul]; exact hnsq _ hqZ
    · rw [hc, neg_one_mul]; exact hnsq _ hqZ.neg
  have hbot : a ∉ (⊥ : IntermediateField ℚ L) := by
    intro h
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 h
    apply hirr
    refine ⟨r, (algebraMap ℚ L).injective ?_⟩
    rw [map_mul, hr, map_intCast, ← ha, pow_two]
  have hint : IsIntegral ℚ a := IsIntegral.of_finite ℚ a
  have hfin : Module.finrank ℚ (IntermediateField.adjoin ℚ {a}) = 2 := by
    have h1 : Module.finrank ℚ (IntermediateField.adjoin ℚ {a}) ≠ 1 := fun h =>
      hbot (IntermediateField.adjoin_simple_eq_bot_iff.1 (IntermediateField.finrank_eq_one_iff.1 h))
    have h0 : 0 < Module.finrank ℚ (IntermediateField.adjoin ℚ {a}) := Module.finrank_pos
    have hle : Module.finrank ℚ (IntermediateField.adjoin ℚ {a}) ≤ 2 := by
      rw [IntermediateField.adjoin.finrank hint]
      have hroot : Polynomial.aeval a (Polynomial.X ^ 2 -
          Polynomial.C (((ZMod.χ₄ (q : ZMod 4) * (q : ℤ) : ℤ)) : ℚ)) = 0 := by
        simp [ha]
      have hne : (Polynomial.X ^ 2 -
          Polynomial.C (((ZMod.χ₄ (q : ZMod 4) * (q : ℤ) : ℤ)) : ℚ)) ≠ 0 :=
        Polynomial.X_pow_sub_C_ne_zero (by norm_num) _
      exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ a hroot) hne).trans_eq
        Polynomial.natDegree_X_pow_sub_C
    omega
  refine ⟨IntermediateField.adjoin ℚ {a}, ⟨hfin, ?_⟩, ?_, ?_, ?_⟩
  · intro K' hK'
    have e := IsCyclotomicExtension.autEquivPow L
      (Polynomial.cyclotomic.irreducible_rat (n := q) hq.pos)
    have : IsCyclic Gal(L/ℚ) := isCyclic_of_surjective e.symm e.symm.surjective
    have hsub := OMAmo231561B.idx2 K'.fixingSubgroup (IntermediateField.adjoin ℚ {a}).fixingSubgroup
      (by rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hK'])
      (by rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hfin])
    rw [← IsGalois.fixedField_fixingSubgroup K', hsub, IsGalois.fixedField_fixingSubgroup]
  · intro h4
    refine ⟨a, ?_, rfl⟩
    rw [ha, ZMod.χ₄_nat_one_mod_four h4]
    simp
  · intro h4
    refine ⟨a, ?_, rfl⟩
    rw [ha, ZMod.χ₄_nat_three_mod_four h4]
    simp
  · intro p hp hpq hsq
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨c, m, hcm, hcop⟩ := OMAmo231561B.arith p q hq2 hpq hsq
    have hg : (IntermediateField.AdjoinSimple.gen ℚ a) ^ 2 =
        (((ZMod.χ₄ (q : ZMod 4) * (q : ℤ) : ℤ)) : IntermediateField.adjoin ℚ {a}) := by
      apply Subtype.ext
      push_cast
      rw [IntermediateField.AdjoinSimple.coe_gen]
      exact_mod_cast ha
    obtain ⟨ωK, h2ω⟩ : ∃ ωK : IntermediateField.adjoin ℚ {a},
        ωK + ωK = 1 + IntermediateField.AdjoinSimple.gen ℚ a :=
      ⟨(1 + IntermediateField.AdjoinSimple.gen ℚ a) / 2, by ring⟩
    have hcmK : ((2 * c - 1) ^ 2 - ((ZMod.χ₄ (q : ZMod 4) * (q : ℤ) : ℤ)) :
        IntermediateField.adjoin ℚ {a}) = 4 * p * m := by
      exact_mod_cast congrArg (Int.cast : ℤ → IntermediateField.adjoin ℚ {a}) hcm
    have hωeq : (ωK - c) * (ωK - ((1 - c : ℤ) : IntermediateField.adjoin ℚ {a})) =
        p * ((-m : ℤ) : IntermediateField.adjoin ℚ {a}) := by
      apply mul_left_cancel₀ (show (4 : IntermediateField.adjoin ℚ {a}) ≠ 0 by norm_num)
      push_cast
      linear_combination hg - hcmK + (2 * ωK + IntermediateField.AdjoinSimple.gen ℚ a - 1) * h2ω
    have hωint : IsIntegral ℤ ωK := by
      obtain ⟨n, hn⟩ : ∃ n : ℤ, n = c - c ^ 2 + p * m := ⟨_, rfl⟩
      refine ⟨Polynomial.X ^ 2 - (Polynomial.X - Polynomial.C n),
        Polynomial.monic_X_pow_sub ?_, ?_⟩
      · exact lt_of_le_of_lt (Polynomial.degree_X_sub_C_le _) (by norm_num)
      · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C]
        rw [eq_intCast, hn]
        push_cast at hωeq ⊢
        linear_combination hωeq
    obtain ⟨ω, hω⟩ : ∃ ω : NumberField.RingOfIntegers (IntermediateField.adjoin ℚ {a}),
        algebraMap _ (IntermediateField.adjoin ℚ {a}) ω = ωK := ⟨⟨ωK, hωint⟩, rfl⟩
    obtain ⟨τ, hτ⟩ : ∃ τ : Gal(L/ℚ), τ a ≠ a := by
      by_contra hc
      push Not at hc
      exact hbot ((IsGalois.mem_bot_iff_fixed a).2 hc)
    have hτ' : τ a = -a := by
      have : (τ a) ^ 2 = a ^ 2 := by rw [← map_pow, ha, map_intCast]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
      · exact absurd h hτ
      · exact h
    have key : ∀ e : ℤ, (p : NumberField.RingOfIntegers (IntermediateField.adjoin ℚ {a})) ∣ ω - e →
        (p : ℤ) ∣ 1 - 2 * e := by
      rintro e ⟨y, hy⟩
      have hyK := congrArg (algebraMap _ (IntermediateField.adjoin ℚ {a})) hy
      rw [map_sub, map_mul, hω, map_intCast, map_natCast] at hyK
      have hyL := congrArg (Subtype.val : IntermediateField.adjoin ℚ {a} → L) hyK
      have h2L := congrArg (Subtype.val : IntermediateField.adjoin ℚ {a} → L) h2ω
      push_cast at hyL h2L
      rw [IntermediateField.AdjoinSimple.coe_gen] at h2L
      have hyint : IsIntegral ℤ ((algebraMap _ (IntermediateField.adjoin ℚ {a}) y : 
          IntermediateField.adjoin ℚ {a}) : L) :=
        map_isIntegral_int (algebraMap (IntermediateField.adjoin ℚ {a}) L)
          (NumberField.RingOfIntegers.isIntegral_coe y)
      exact OMAmo231561B.notdvd a τ hτ' _ hyint e p hp.ne_zero
        (by linear_combination 2 * hyL - h2L)
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have hcop' : IsCoprime (c - (1 - c)) (p : ℤ) := by
      have : c - (1 - c) = 2 * c - 1 := by ring
      rw [this]; exact hcop
    refine OMAmo231561B.split _ (by convert hfin using 2; exact Subsingleton.elim _ _) p hp ω c (1 - c) (-m) ?_ hcop' ?_ ?_
    · apply NumberField.RingOfIntegers.ext
      have := hωeq
      push_cast at this ⊢
      rw [← hω] at this
      exact this
    · intro hd
      have h1 := key c hd
      have h2 : (p : ℤ) ∣ 2 * c - 1 := by
        have := dvd_neg.2 h1
        rwa [neg_sub] at this
      exact hpZ.not_isUnit (hcop.isUnit_of_dvd' h2 dvd_rfl)
    · intro hd
      have hd' : (p : NumberField.RingOfIntegers (IntermediateField.adjoin ℚ {a})) ∣
          ω - ((1 - c : ℤ) : NumberField.RingOfIntegers (IntermediateField.adjoin ℚ {a})) := by
        exact_mod_cast hd
      have h1 := key (1 - c) hd'
      have h2 : (p : ℤ) ∣ 2 * c - 1 := by
        have e : 1 - 2 * (1 - c) = 2 * c - 1 := by ring
        rwa [e] at h1
      exact hpZ.not_isUnit (hcop.isUnit_of_dvd' h2 dvd_rfl)
