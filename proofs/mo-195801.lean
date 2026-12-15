import OMAStatements.S_mo_195801

open scoped WithZero
open OMA.S_mo_195801

section Helpers

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)

private lemma le_centerLocalRing (A : Subring K) : A ≤ centerLocalRing v A :=
  fun x hx => ⟨x, hx, 1, A.one_mem, map_one v, (div_one x).symm⟩

private lemma centerLocalRing_mono {A D : Subring K} (h : A ≤ D) :
    centerLocalRing v A ≤ centerLocalRing v D := by
  rintro x ⟨a, ha, b, hb, hvb, rfl⟩
  exact ⟨a, h ha, b, h hb, hvb, rfl⟩

private lemma centerLocalRing_le_valuationSubring {A : Subring K}
    (hA : A ≤ v.valuationSubring.toSubring) :
    centerLocalRing v A ≤ v.valuationSubring.toSubring := by
  rintro x ⟨a, ha, b, hb, hvb, rfl⟩
  change v (a / b) ≤ 1
  rw [map_div₀, hvb, div_one]
  exact hA ha

private lemma centerLocalRing_idem (A : Subring K) :
    centerLocalRing v (centerLocalRing v A) = centerLocalRing v A := by
  apply le_antisymm _ (le_centerLocalRing v _)
  rintro x ⟨_, ⟨a, ha, b, hb, hvb, rfl⟩, _, ⟨c, hc, d, hd, hvd, rfl⟩, hvcd, rfl⟩
  have hvc : v c = 1 := by
    rw [map_div₀, hvd, div_one] at hvcd
    exact hvcd
  have hb0 : b ≠ 0 := by rintro rfl; simp at hvb
  have hc0 : c ≠ 0 := by rintro rfl; simp at hvc
  have hd0 : d ≠ 0 := by rintro rfl; simp at hvd
  refine ⟨a * d, A.mul_mem ha hd, b * c, A.mul_mem hb hc,
    by rw [map_mul, hvb, hvc, mul_one], ?_⟩
  field_simp [hb0, hc0, hd0]

private lemma blowupChart_le_valuationSubring {A : Subring K} {t : K}
    (hA : A ≤ v.valuationSubring.toSubring) (ht0 : t ≠ 0)
    (hmax : ∀ a ∈ A, v a < 1 → v a ≤ v t) :
    blowupChart v A t ≤ v.valuationSubring.toSubring := by
  unfold blowupChart
  rw [Subring.closure_le]
  rintro z (hz | ⟨a, ha, hva, rfl⟩)
  · exact hA hz
  · change v (a / t) ≤ 1
    rw [map_div₀]
    have hvt0 : v t ≠ 0 := (Valuation.ne_zero_iff v).mpr ht0
    exact (div_le_one₀ (zero_lt_iff.mpr hvt0)).mpr (hmax a ha hva)

private lemma exists_nat_of_le_one {x : K} (hx0 : x ≠ 0) (hx1 : v x ≤ 1) :
    ∃ m : ℕ, v x = WithZero.coe (Multiplicative.ofAdd (-(m : ℤ))) := by
  have hv0 : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx0
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hv0
  have hle : g ≤ (1 : Multiplicative ℤ) := by
    have : (g : ℤᵐ⁰) ≤ (1 : ℤᵐ⁰) := by rw [hg]; exact hx1
    exact WithZero.coe_le_coe.mp this
  have hle' : Multiplicative.toAdd g ≤ (0 : ℤ) := hle
  refine ⟨(-Multiplicative.toAdd g).toNat, ?_⟩
  rw [← hg]
  congr 1
  have hneg : 0 ≤ -Multiplicative.toAdd g := by omega
  have hcast : ((-Multiplicative.toAdd g).toNat : ℤ) = -Multiplicative.toAdd g :=
    Int.toNat_of_nonneg hneg
  rw [hcast, neg_neg]
  rfl

private lemma exists_blowupStep {A : Subring K}
    (hex : ∃ a ∈ A, a ≠ 0 ∧ v a < 1) :
    ∃ t ∈ A, t ≠ 0 ∧ v t < 1 ∧ (∀ a ∈ A, v a < 1 → v a ≤ v t) ∧
      BlowupStep v A (centerLocalRing v (blowupChart v A t)) := by
  classical
  have hne : ∃ n : ℕ, ∃ a ∈ A, a ≠ 0 ∧ v a = WithZero.coe (Multiplicative.ofAdd (-((n + 1 : ℕ) : ℤ))) := by
    obtain ⟨a, ha, ha0, hva⟩ := hex
    obtain ⟨m, hm⟩ := exists_nat_of_le_one v ha0 (le_of_lt hva)
    cases m with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, ofAdd_zero, WithZero.coe_one] at hm
      exact absurd hm (ne_of_lt hva)
    | succ n => exact ⟨n, a, ha, ha0, hm⟩
  let n₀ := Nat.find hne
  obtain ⟨t, htA, ht0, hvt⟩ := Nat.find_spec hne
  have hvt_lt : v t < 1 := by
    rw [hvt]
    show WithZero.coe (Multiplicative.ofAdd (-((n₀ + 1 : ℕ) : ℤ))) < WithZero.coe (Multiplicative.ofAdd (0 : ℤ))
    rw [WithZero.coe_lt_coe]
    show (-((n₀ + 1 : ℕ) : ℤ)) < (0 : ℤ)
    omega
  have hmax : ∀ a ∈ A, v a < 1 → v a ≤ v t := by
    intro a ha hva
    by_cases ha0 : a = 0
    · subst ha0; simp
    · obtain ⟨m, hm⟩ := exists_nat_of_le_one v ha0 (le_of_lt hva)
      cases m with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, ofAdd_zero, WithZero.coe_one] at hm
        exact absurd hm (ne_of_lt hva)
      | succ n =>
        have hle : n₀ ≤ n := Nat.find_min' hne ⟨a, ha, ha0, hm⟩
        rw [hm, hvt]
        rw [WithZero.coe_le_coe]
        show (-((n + 1 : ℕ) : ℤ)) ≤ (-((n₀ + 1 : ℕ) : ℤ))
        omega
  exact ⟨t, htA, ht0, hvt_lt, hmax, t, htA, ht0, hvt_lt, hmax, rfl⟩

private lemma reach_element {A : Subring K} (z : K) (hz : v z ≤ 1)
    (hA_le : A ≤ v.valuationSubring.toSubring)
    (hA_loc : centerLocalRing v A = A)
    (hfrac : ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b) :
    ∃ D : Subring K, Relation.ReflTransGen (BlowupStep v) A D ∧
      A ≤ D ∧ D ≤ v.valuationSubring.toSubring ∧ centerLocalRing v D = D ∧ z ∈ D := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac
  obtain ⟨m, hm⟩ := exists_nat_of_le_one v hb0 (hA_le hb)
  induction m using Nat.strong_induction_on generalizing A a b with
  | h m ih =>
    cases m with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, ofAdd_zero, WithZero.coe_one] at hm
      refine ⟨A, Relation.ReflTransGen.refl, le_rfl, hA_le, hA_loc, ?_⟩
      rw [← hA_loc]
      exact ⟨a, ha, b, hb, hm, rfl⟩
    | succ k =>
      have hvb_lt : v b < 1 := by
        rw [hm]
        show WithZero.coe (Multiplicative.ofAdd (-((k + 1 : ℕ) : ℤ))) < WithZero.coe (Multiplicative.ofAdd (0 : ℤ))
        rw [WithZero.coe_lt_coe]
        show (-((k + 1 : ℕ) : ℤ)) < (0 : ℤ)
        omega
      have hva_lt : v a < 1 := by
        rw [map_div₀] at hz
        have hvb0 : v b ≠ 0 := (Valuation.ne_zero_iff v).mpr hb0
        have hle : v a ≤ v b := (div_le_one₀ (zero_lt_iff.mpr hvb0)).mp hz
        exact lt_of_le_of_lt hle hvb_lt
      obtain ⟨t, htA, ht0, hvt_lt, hmax, hstep⟩ := exists_blowupStep v ⟨b, hb, hb0, hvb_lt⟩
      let A₁ := centerLocalRing v (blowupChart v A t)
      have hA_le_A₁ : A ≤ A₁ :=
        le_trans (fun x hx => Subring.subset_closure (Or.inl hx)) (le_centerLocalRing v _)
      have hA₁_le : A₁ ≤ v.valuationSubring.toSubring :=
        centerLocalRing_le_valuationSubring v (blowupChart_le_valuationSubring v hA_le ht0 hmax)
      have hA₁_loc : centerLocalRing v A₁ = A₁ := centerLocalRing_idem v _
      have ha' : a / t ∈ A₁ :=
        le_centerLocalRing v _ (Subring.subset_closure (Or.inr ⟨a, ha, hva_lt, rfl⟩))
      have hb' : b / t ∈ A₁ :=
        le_centerLocalRing v _ (Subring.subset_closure (Or.inr ⟨b, hb, hvb_lt, rfl⟩))
      have hb'0 : b / t ≠ 0 := div_ne_zero hb0 ht0
      have hdiv_eq : a / b = (a / t) / (b / t) := by field_simp [hb0, ht0]
      have hz' : v ((a / t) / (b / t)) ≤ 1 := by rwa [← hdiv_eq]
      obtain ⟨d, hd⟩ := exists_nat_of_le_one v ht0 (le_of_lt hvt_lt)
      have hd_pos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0
        simp only [Nat.cast_zero, neg_zero, ofAdd_zero, WithZero.coe_one] at hd
        exact absurd hd (ne_of_lt hvt_lt)
      have hvb_le_vt : v b ≤ v t := hmax b hb hvb_lt
      have hd_le : d ≤ k + 1 := by
        rw [hm, hd, WithZero.coe_le_coe] at hvb_le_vt
        have : (-((k + 1 : ℕ) : ℤ)) ≤ (-(d : ℤ)) := hvb_le_vt
        omega
      let m' := (k + 1) - d
      have hm'_lt : m' < k + 1 := by omega
      have hvb' : v (b / t) = WithZero.coe (Multiplicative.ofAdd (-(m' : ℤ))) := by
        rw [map_div₀, hm, hd, ← WithZero.coe_div]
        congr 1
        show (-((k + 1 : ℕ) : ℤ)) - (-(d : ℤ)) = -(m' : ℤ)
        omega
      obtain ⟨D, hrel, hA₁D, hD_le, hD_loc, hzD⟩ :=
        ih m' hm'_lt hA₁_le hA₁_loc (a / t) ha' (b / t) hb' hb'0 hz' hvb'
      rw [← hdiv_eq] at hzD
      exact ⟨D, Relation.ReflTransGen.head hstep hrel, le_trans hA_le_A₁ hA₁D, hD_le, hD_loc, hzD⟩

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_195801.main := by
  intro k K _ _ _ C B hC hB _ _ v hv hcenter hdivisor
  have hB_le : B.toSubring ≤ v.valuationSubring.toSubring := by
    rw [← hdivisor]
    exact le_centerLocalRing v B.toSubring
  obtain ⟨S, hS⟩ := hB
  have hS_sub : (S : Set K) ⊆ v.valuationSubring.toSubring := by
    intro s hs
    have : s ∈ B := by rw [← hS]; exact Algebra.subset_adjoin hs
    exact hB_le this
  let A₀ := centerLocalRing v C.toSubring
  have hA₀_le : A₀ ≤ v.valuationSubring.toSubring := centerLocalRing_le_valuationSubring v hcenter
  have hA₀_loc : centerLocalRing v A₀ = A₀ := centerLocalRing_idem v C.toSubring
  have hC_le_A₀ : C.toSubring ≤ A₀ := le_centerLocalRing v C.toSubring
  have hreach_finset : ∀ T : Finset K, (T : Set K) ⊆ v.valuationSubring.toSubring →
      ∃ D : Subring K, Relation.ReflTransGen (BlowupStep v) A₀ D ∧
        A₀ ≤ D ∧ D ≤ v.valuationSubring.toSubring ∧ centerLocalRing v D = D ∧
        (T : Set K) ⊆ D := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨A₀, Relation.ReflTransGen.refl, le_rfl, hA₀_le, hA₀_loc, by simp⟩
    | @insert x T hx ih =>
      intro hT
      have hx_val : v x ≤ 1 := hT (Finset.mem_coe.mpr (Finset.mem_insert_self x T))
      have hT_sub : (T : Set K) ⊆ v.valuationSubring.toSubring :=
        fun y hy => hT (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy)))
      obtain ⟨D₁, hrel₁, hA₀D₁, hD₁_le, hD₁_loc, hTD₁⟩ := ih hT_sub
      obtain ⟨a, b, hb0, hab⟩ := IsFractionRing.div_surjective (A := C) x
      have hfrac : ∃ a' ∈ D₁, ∃ b' ∈ D₁, b' ≠ 0 ∧ x = a' / b' := by
        refine ⟨(a : K), hA₀D₁ (hC_le_A₀ a.property), (b : K), hA₀D₁ (hC_le_A₀ b.property), ?_, ?_⟩
        · exact fun h => nonZeroDivisors.ne_zero hb0 (Subtype.ext h)
        · exact hab.symm
      obtain ⟨D₂, hrel₂, hD₁D₂, hD₂_le, hD₂_loc, hxD₂⟩ :=
        reach_element v x hx_val hD₁_le hD₁_loc hfrac
      refine ⟨D₂, hrel₁.trans hrel₂, le_trans hA₀D₁ hD₁D₂, hD₂_le, hD₂_loc, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyT
      · exact hxD₂
      · exact hD₁D₂ (hTD₁ (Finset.mem_coe.mpr hyT))
  obtain ⟨D, hrel, hA₀D, hD_le, hD_loc, hSD⟩ := hreach_finset S hS_sub
  have hB_le_D : B.toSubring ≤ D := by
    intro x hx
    rw [← hS] at hx
    let Dalg : Subalgebra k K :=
      { carrier := D
        mul_mem' := D.mul_mem'
        add_mem' := D.add_mem'
        algebraMap_mem' := fun r => hA₀D (hC_le_A₀ (C.algebraMap_mem r)) }
    have hD_alg : Algebra.adjoin k (S : Set K) ≤ Dalg := by
      rw [Algebra.adjoin_le_iff]
      exact hSD
    exact hD_alg hx
  have hD_eq : D = centerLocalRing v B.toSubring := by
    apply le_antisymm
    · rw [hdivisor]; exact hD_le
    · rw [← hD_loc]; exact centerLocalRing_mono v hB_le_D
  constructor
  · rw [← hD_eq]; exact hrel
  · rw [hdivisor]
    have hpid : IsPrincipalIdealRing v.valuationSubring := by
      constructor
      intro I
      classical
      by_cases hI : I = ⊥
      · subst hI; exact ⟨0, by simp⟩
      · have hex : ∃ x ∈ I, x ≠ 0 := by
          by_contra h
          push Not at h
          apply hI
          ext x
          simp only [Submodule.mem_bot]
          exact ⟨fun hx => h x hx, fun hx => by rw [hx]; exact I.zero_mem⟩
        have hne : ∃ m : ℕ, ∃ x ∈ I, x ≠ 0 ∧ v (x : K) = WithZero.coe (Multiplicative.ofAdd (-(m : ℤ))) := by
          obtain ⟨x, hxI, hx0⟩ := hex
          have hx0' : (x : K) ≠ 0 := fun h => hx0 (Subtype.ext h)
          obtain ⟨m, hm⟩ := exists_nat_of_le_one v hx0' x.property
          exact ⟨m, x, hxI, hx0, hm⟩
        let m₀ := Nat.find hne
        obtain ⟨g, hgI, hg0, hvg⟩ := Nat.find_spec hne
        have hg0' : (g : K) ≠ 0 := fun h => hg0 (Subtype.ext h)
        refine ⟨g, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgI))⟩
        intro y hyI
        rw [Ideal.mem_span_singleton]
        by_cases hy0 : y = 0
        · subst hy0; exact ⟨0, by simp⟩
        · have hy0' : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
          obtain ⟨m, hm⟩ := exists_nat_of_le_one v hy0' y.property
          have hle : m₀ ≤ m := Nat.find_min' hne ⟨y, hyI, hy0, hm⟩
          have hq_val : v ((y : K) / (g : K)) ≤ 1 := by
            rw [map_div₀]
            have hvg0 : v (g : K) ≠ 0 := (Valuation.ne_zero_iff v).mpr hg0'
            refine (div_le_one₀ (zero_lt_iff.mpr hvg0)).mpr ?_
            rw [hm, hvg, WithZero.coe_le_coe]
            show (-(m : ℤ)) ≤ (-(m₀ : ℤ))
            omega
          refine ⟨⟨(y : K) / (g : K), hq_val⟩, ?_⟩
          apply Subtype.ext
          change (y : K) = (g : K) * ((y : K) / (g : K))
          field_simp [hg0']
    have hnotfield : ¬ IsField v.valuationSubring := by
      intro hf
      obtain ⟨π, hπ⟩ := hv (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)))
      have hπ_le : v π ≤ 1 := by
        rw [hπ]
        show WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) ≤ WithZero.coe (Multiplicative.ofAdd (0 : ℤ))
        rw [WithZero.coe_le_coe]
        show (-1 : ℤ) ≤ (0 : ℤ)
        omega
      have hπ0 : (⟨π, hπ_le⟩ : v.valuationSubring) ≠ 0 := by
        intro h
        have h1 : π = 0 := congrArg Subtype.val h
        rw [h1, map_zero] at hπ
        exact WithZero.zero_ne_coe hπ
      obtain ⟨u, hu⟩ := hf.mul_inv_cancel hπ0
      have h1 : π * (u : K) = 1 := congrArg Subtype.val hu
      have hv1 : v π * v (u : K) = 1 := by rw [← map_mul, h1, map_one]
      have hvu : v (u : K) ≤ 1 := u.property
      have hlt : v π * v (u : K) < 1 := by
        have hπ_lt : v π < 1 := by
          rw [hπ]
          show WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) < WithZero.coe (Multiplicative.ofAdd (0 : ℤ))
          rw [WithZero.coe_lt_coe]
          show (-1 : ℤ) < (0 : ℤ)
          omega
        calc v π * v (u : K) ≤ v π * 1 := mul_le_mul_of_nonneg_left hvu zero_le'
          _ = v π := mul_one _
          _ < 1 := hπ_lt
      exact ne_of_lt hlt hv1
    exact IsPrincipalIdealRing.ringKrullDim_eq_one v.valuationSubring hnotfield
