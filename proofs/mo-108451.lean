import OMAStatements.S_mo_108451
import Mathlib
-- Credit: @pankajarm

theorem OMA.x286w3_conjpow {G : Type} [Group G] (h g : G) (j : ℤ)
    (hc : h * g * h⁻¹ = g ^ j) : ∀ n : ℕ, h ^ n * g * (h ^ n)⁻¹ = g ^ (j ^ n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc h ^ (n+1) * g * (h ^ (n+1))⁻¹ = h * (h ^ n * g * (h ^ n)⁻¹) * h⁻¹ := by group
      _ = h * g ^ (j ^ n) * h⁻¹ := by rw [ih]
      _ = (h * g * h⁻¹) ^ (j ^ n) := by rw [conj_zpow]
      _ = g ^ (j ^ (n+1)) := by rw [hc, ← zpow_mul, pow_succ, mul_comm]

theorem OMA.x286w3_zmod : ∀ a : ZMod 7, 3 * a - 1 = 0 → a ^ 14 - 1 = 0 → False := by
  decide

theorem OMA.x286w3_divs : ∀ n : ℕ, n ∣ 156 → n % 7 = 1 → n = 1 ∨ n = 78 := by
  intro n h1 h2
  have : n ≤ 156 := Nat.le_of_dvd (by norm_num) h1
  interval_cases n <;> omega

theorem OMA.x286w3_group {G : Type} [Group G] [Finite G] (hG : Nat.card G = 1092)
    (x y : G) (hx : orderOf x = 2) (hy : y ^ 3 = 1) (hg : orderOf (x * y) = 7)
    (h : G) (j : ℤ) (hc : h * (x * y) * h⁻¹ = (x * y) ^ j) (hj : (7 : ℤ) ∣ 3 * j - 1) :
    False := by
  set g := x * y with hgdef
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hP : Nat.card (Subgroup.zpowers g) = 7 := by rw [Nat.card_zpowers, hg]
  have hfac : (Nat.card G).factorization 7 = 1 := by
    rw [hG, show (1092 : ℕ) = 7 * 156 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
    simp only [Finsupp.add_apply]
    rw [Nat.Prime.factorization_self (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  let S : Sylow 7 G := Sylow.ofCard (Subgroup.zpowers g) (by rw [hP, hfac]; norm_num)
  have hS : (S : Subgroup G) = Subgroup.zpowers g := rfl
  have hidx : (S : Subgroup G).index = 156 := by
    have := Subgroup.card_mul_index (S : Subgroup G)
    have h7 : Nat.card (S : Subgroup G) = 7 := hP
    rw [h7, hG] at this
    omega
  have hmod := card_sylow_modEq_one 7 G
  have hdvd := Sylow.card_dvd_index S
  rw [hidx] at hdvd
  rcases OMA.x286w3_divs _ hdvd hmod with h1 | h78
  · -- normal case
    have : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.mp h1).1
    have hn : (Subgroup.zpowers g).Normal := Sylow.normal_of_subsingleton S
    let φ := QuotientGroup.mk' (Subgroup.zpowers g)
    have hφg : φ g = 1 := (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_zpowers g)
    have hxy : φ x * φ y = 1 := by rw [← map_mul]; exact hφg
    have hy' : φ y = (φ x)⁻¹ := eq_inv_of_mul_eq_one_right hxy
    have hx2 : x ^ 2 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
    have hx3 : x ^ 3 = x := by rw [pow_succ, hx2, one_mul]
    have : φ x = 1 := by
      have e1 : φ y ^ 3 = 1 := by rw [← map_pow, hy, map_one]
      rw [hy', inv_pow, inv_eq_one, ← map_pow, hx3] at e1
      exact e1
    have hxm : x ∈ Subgroup.zpowers g := (QuotientGroup.eq_one_iff x).mp this
    have := Subgroup.orderOf_dvd_natCard (Subgroup.zpowers g) hxm
    rw [hx, hP] at this
    omega
  · -- 78 Sylows: normalizer has order 14
    have hg7 : g ^ (7 : ℤ) = 1 := by
      rw [show (7:ℤ) = ((7:ℕ):ℤ) by rfl, zpow_natCast, ← hg]; exact pow_orderOf_eq_one g
    have hg3 : h⁻¹ * g * h = g ^ (3 : ℤ) := by
      have e : g ^ (3 * j) = g := by
        obtain ⟨m, hm⟩ := hj
        rw [show 3 * j = 7 * m + 1 by omega, zpow_add, zpow_mul, hg7, one_zpow, one_mul,
          zpow_one]
      have : h * g ^ (3 : ℤ) * h⁻¹ = g := by
        rw [← conj_zpow, hc, ← zpow_mul, mul_comm, e]
      calc h⁻¹ * g * h = h⁻¹ * (h * g ^ (3 : ℤ) * h⁻¹) * h := by rw [this]
        _ = g ^ (3 : ℤ) := by group
    have hmem' : h ∈ Subgroup.normalizer ((S : Subgroup G) : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro n
      simp only [hS, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨j * k, by rw [← conj_zpow, hc, ← zpow_mul]⟩
      · rintro ⟨k, hk⟩
        refine ⟨3 * k, ?_⟩
        symm
        calc n = h⁻¹ * (h * n * h⁻¹) * h := by group
          _ = h⁻¹ * g ^ k * h⁻¹⁻¹ := by rw [← hk, inv_inv]
          _ = (h⁻¹ * g * h⁻¹⁻¹) ^ k := conj_zpow.symm
          _ = (g ^ (3 : ℤ)) ^ k := by rw [inv_inv, hg3]
          _ = g ^ (3 * k) := by rw [← zpow_mul]
    have hmem : h ∈ Subgroup.normalizer (S : Set G) := hmem'
    have hN : Nat.card (Subgroup.normalizer (S : Set G)) = 14 := by
      have e1 := Sylow.card_eq_index_normalizer S
      have e2 := Subgroup.card_mul_index (Subgroup.normalizer (S : Set G))
      rw [← e1, h78, hG] at e2
      omega
    have h14 : h ^ 14 = 1 := by
      have := pow_card_eq_one' (x := (⟨h, hmem⟩ : Subgroup.normalizer (S : Set G)))
      rw [hN] at this
      have := congrArg Subtype.val this
      simpa using this
    have e := OMA.x286w3_conjpow h g j hc 14
    rw [h14] at e
    simp only [one_mul, inv_one, mul_one] at e
    have e2 : g ^ (j ^ 14 - 1) = 1 := by
      rw [zpow_sub, ← e, zpow_one, mul_inv_cancel]
    rw [← orderOf_dvd_iff_zpow_eq_one, hg] at e2
    apply OMA.x286w3_zmod (j : ZMod 7)
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hj
      push_cast at this; exact this
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr e2
      push_cast at this; exact this

theorem OMA.x286w3_resid {k K Γ : Type} [Field k] [Field K] [Algebra k K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (hv : OMA.S_mo_108451.point k v) (φ : K →+* K) (hφ : ∀ a, v (φ a) = v a)
    (hφc : ∀ c : k, φ (algebraMap k K c) = algebraMap k K c)
    (r : K) (hr : v r = 1) (lam : k) (hlam : lam ≠ 0)
    (hφr : φ r = algebraMap k K lam * r) : lam = 1 := by
  obtain ⟨-, hconst, hres⟩ := hv
  obtain ⟨c, hc⟩ := hres r hr
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [hr] at hc
  have e1 : v (algebraMap k K lam * r - algebraMap k K c) < 1 := by
    rw [← hφr, ← hφc, ← map_sub, hφ]; exact hc
  have e2 : v (algebraMap k K lam * r - algebraMap k K lam * algebraMap k K c) < 1 := by
    rw [← mul_sub, map_mul, hconst lam hlam, one_mul]; exact hc
  by_contra hne
  have hz : (lam - 1) * c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) hc0
  have e3 : v (algebraMap k K ((lam - 1) * c)) = 1 := hconst _ hz
  have e4 : algebraMap k K ((lam - 1) * c) =
      (algebraMap k K lam * r - algebraMap k K c) -
        (algebraMap k K lam * r - algebraMap k K lam * algebraMap k K c) := by
    rw [map_mul, map_sub, map_one]; ring
  have e5 := Valuation.map_sub v (algebraMap k K lam * r - algebraMap k K c)
    (algebraMap k K lam * r - algebraMap k K lam * algebraMap k K c)
  rw [← e4, e3] at e5
  have := max_lt e1 e2
  exact absurd (lt_of_le_of_lt e5 this) (lt_irrefl _)

theorem OMA.x286w3_tau {k : Type} [Field k] [CharZero k] [Normal ℚ k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ 91) : ∃ τ : k ≃ₐ[ℚ] k, τ ζ = ζ ^ 66 := by
  have h66 : IsPrimitiveRoot (ζ ^ 66) 91 := hζ.pow_of_coprime 66 (by norm_num)
  have hc : IsConjRoot ℚ (ζ ^ 66) ζ := by
    unfold IsConjRoot
    rw [← Polynomial.cyclotomic_eq_minpoly_rat h66 (by norm_num),
      ← Polynomial.cyclotomic_eq_minpoly_rat hζ (by norm_num)]
  exact hc.exists_algEquiv

theorem OMA.x286w3_eigen {G k K : Type} [Group G] [Field k] [Field K] [Algebra k K]
    (ρ : G →* (K ≃ₐ[k] K)) (hρ : Function.Injective ρ) (g : G) (hg : orderOf g = 7)
    (ω : k) (hω : ω ^ 7 = 1) :
    ∃ t : K, t ≠ 0 ∧ ρ g t = algebraMap k K ω * t := by
  set ψ := ρ g with hψ
  let T : K → K := fun a => ∑ i : Fin 7, algebraMap k K (ω ^ (7 - (i : ℕ))) * (ψ ^ (i : ℕ)) a
  have heig : ∀ a, ψ (T a) = algebraMap k K ω * T a := by
    intro a
    have hb : ∀ n : ℕ, ψ ((ψ ^ n) a) = (ψ ^ (n+1)) a := by
      intro n; rw [pow_succ', AlgEquiv.mul_apply]
    have hb7 : (ψ ^ 7) a = a := by
      rw [hψ, ← map_pow, ← hg, pow_orderOf_eq_one, map_one, AlgEquiv.one_apply]
    have hw7 : (algebraMap k K ω) ^ 7 = 1 := by rw [← map_pow, hω, map_one]
    simp only [T, Fin.sum_univ_seven, map_add, map_mul, AlgEquiv.commutes, hb]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, map_pow, pow_zero, AlgEquiv.one_apply]
    norm_num
    have hb7' : ψ (ψ (ψ (ψ (ψ (ψ (ψ a)))))) = a := by
      have := hb7
      simp only [pow_succ', AlgEquiv.mul_apply, pow_zero, AlgEquiv.one_apply] at this
      exact this
    linear_combination (exp := 1) (-(algebraMap k K ω) * a) * hw7 + (algebraMap k K ω) * hb7'
  by_contra hne
  push Not at hne
  have hzero : ∀ a, T a = 0 := by
    intro a
    by_contra h0
    exact hne (T a) h0 (heig a)
  let f : Fin 7 → (K →* K) := fun i => ((ψ ^ (i : ℕ) : K ≃ₐ[k] K) : K →* K)
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : ψ ^ (i : ℕ) = ψ ^ (j : ℕ) := by
      ext a
      exact DFunLike.congr_fun hij a
    rw [hψ, ← map_pow, ← map_pow] at h1
    have h2 := hρ h1
    have := pow_injOn_Iio_orderOf (x := g) (by rw [hg]; exact i.2 : (i : ℕ) ∈ Set.Iio (orderOf g))
      (by rw [hg]; exact j.2 : (j : ℕ) ∈ Set.Iio (orderOf g)) h2
    exact Fin.ext this
  have hli := (linearIndependent_monoidHom K K).comp f hinj
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun i => algebraMap k K (ω ^ (7 - (i : ℕ)))) (by
    funext a
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hzero a) 0
  simp [hω] at this

theorem OMA.x286w3_core {G k K Γ : Type} [Group G] [Finite G] [Field k] [CharZero k]
    [Field K] [Algebra k K] [LinearOrderedCommGroupWithZero Γ]
    (ρ : G →* (K ≃ₐ[k] K)) (hρ : Function.Injective ρ) (hG : Nat.card G = 1092)
    (x y : G) (hx : orderOf x = 2) (hy : y ^ 3 = 1) (hg : orderOf (x * y) = 7)
    (v : Valuation K Γ) (hv : OMA.S_mo_108451.point k v)
    (h7 : Nat.card (OMA.S_mo_108451.stab ρ v) = 7) (hgv : x * y ∈ OMA.S_mo_108451.stab ρ v)
    (hw : ∀ w : Valuation K Γ, OMA.S_mo_108451.point k w →
      Nat.card (OMA.S_mo_108451.stab ρ w) = 7 → ∃ h : G, ∀ a, w a = v (ρ h a))
    (τ : k ≃ₐ[ℚ] k) (ω : k) (hω : IsPrimitiveRoot ω 7) (hτω : τ ω = ω ^ 3)
    (σ : K ≃+* K) (hσc : ∀ c : k, σ (algebraMap k K c) = algebraMap k K (τ c))
    (hσg : ∀ g a, σ (ρ g a) = ρ g (σ a)) : False := by
  set g := x * y with hgdef
  obtain ⟨t, ht0, hte⟩ := OMA.x286w3_eigen ρ hρ g hg ω hω.pow_eq_one
  -- the transported valuation
  let w : Valuation K Γ := v.comap σ.toRingHom
  have hwa : ∀ a, w a = v (σ a) := fun a => rfl
  have hwpt : OMA.S_mo_108451.point k w := by
    obtain ⟨hs, hconst, hres⟩ := hv
    refine ⟨?_, ?_, ?_⟩
    · intro γ
      obtain ⟨a, ha⟩ := hs γ
      exact ⟨σ.symm a, by rw [hwa, RingEquiv.apply_symm_apply, ha]⟩
    · intro c hc
      rw [hwa, hσc]
      exact hconst _ (by simpa using hc)
    · intro a ha
      rw [hwa] at ha
      obtain ⟨c, hc⟩ := hres _ ha
      refine ⟨τ.symm c, ?_⟩
      rw [hwa, map_sub, hσc, AlgEquiv.apply_symm_apply]
      exact hc
  have hstab : OMA.S_mo_108451.stab ρ w = OMA.S_mo_108451.stab ρ v := by
    ext g'
    change (∀ a, w (ρ g' a) = w a) ↔ (∀ a, v (ρ g' a) = v a)
    constructor
    · intro H b
      have := H (σ.symm b)
      rw [hwa, hwa, hσg, RingEquiv.apply_symm_apply] at this
      exact this
    · intro H a
      rw [hwa, hwa, hσg]
      exact H _
  obtain ⟨h, hh⟩ := hw w hwpt (by rw [hstab, h7])
  have hh' : ∀ a, v (σ a) = v (ρ h a) := hh
  -- conjugate lies in the stabilizer
  have hconj : h * g * h⁻¹ ∈ OMA.S_mo_108451.stab ρ v := by
    intro b
    have e : ρ (h * g * h⁻¹) b = ρ h (ρ g (ρ h⁻¹ b)) := by
      simp only [map_mul, AlgEquiv.mul_apply]
    have eb : b = ρ h (ρ h⁻¹ b) := by
      rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
    rw [e, ← hh', hσg, hgv, hh', ← eb]
  have hzp : Subgroup.zpowers g = OMA.S_mo_108451.stab ρ v := by
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le]; exact hgv
    · rw [h7, Nat.card_zpowers, hg]
  rw [← hzp, ← mem_powers_iff_mem_zpowers] at hconj
  obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp hconj
  -- eigenvalues
  have hpowt : ∀ m : ℕ, ρ (g ^ m) t = algebraMap k K (ω ^ m) * t := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, map_mul, AlgEquiv.mul_apply, hte, map_mul, AlgEquiv.commutes, ih]
      rw [map_pow, map_pow, pow_succ]; ring
  set s := σ t with hs
  set s' := ρ h t with hs'
  have hs0 : s ≠ 0 := by rw [hs]; exact (map_ne_zero σ).mpr ht0
  have hs'0 : s' ≠ 0 := by rw [hs']; exact (map_ne_zero _).mpr ht0
  have hvs : v s = v s' := hh' t
  have hvs'0 : v s' ≠ 0 := (Valuation.ne_zero_iff v).mpr hs'0
  have e1 : ρ (g ^ n) s = algebraMap k K (ω ^ (3 * n)) * s := by
    rw [hs, ← hσg, hpowt, map_mul, hσc, map_pow, hτω, ← pow_mul]
  have e2 : ρ (g ^ n) s' = algebraMap k K ω * s' := by
    rw [hn, hs', map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      ← AlgEquiv.mul_apply (ρ h⁻¹), ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply,
      hte, map_mul, AlgEquiv.commutes]
  have hω0 : ω ≠ 0 := hω.ne_zero (by norm_num)
  have key := OMA.x286w3_resid v hv (ρ (g ^ n) : K →+* K) (by
      intro a
      have := hzp ▸ (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) n)
      exact this a) (fun c => AlgEquiv.commutes _ c) (s / s') (by
      rw [map_div₀, hvs, div_self hvs'0]) (ω ^ (3 * n) / ω)
    (div_ne_zero (pow_ne_zero _ hω0) hω0) (by
      change ρ (g ^ n) (s / s') = _
      rw [map_div₀, e1, e2, map_div₀]
      field_simp)
  have hz : ω ^ ((3 * n : ℕ) - 1 : ℤ) = 1 := by
    rw [zpow_sub₀ hω0, zpow_natCast, zpow_one]; exact key
  rw [hω.zpow_eq_one_iff_dvd] at hz
  have hc : h * g * h⁻¹ = g ^ (n : ℤ) := by rw [zpow_natCast]; exact hn.symm
  exact OMA.x286w3_group hG x y hx hy hg h (n : ℤ) hc (by push_cast at hz; exact hz)

theorem OMA.solution : type_of% @OMA.S_mo_108451.main := by
  intro G k K Γ _ _ _ _ _ _ _ _ ρ hρ hG x y hx hy hg v hv h7 hgv hw ζ hζ
  obtain ⟨τ, hτ⟩ := OMA.x286w3_tau ζ hζ
  have h91 : ζ ^ 91 = 1 := hζ.pow_eq_one
  refine ⟨τ, ?_, ?_⟩
  · rw [map_pow, hτ, ← pow_mul, show 66 * 7 = 91 * 5 + 7 by norm_num, pow_add, pow_mul, h91,
      one_pow, one_mul]
  · rintro ⟨σ, hσc, hσg⟩
    have hω : IsPrimitiveRoot (ζ ^ 13) 7 := hζ.pow (by norm_num) (by norm_num)
    have hτω : τ (ζ ^ 13) = (ζ ^ 13) ^ 3 := by
      rw [map_pow, hτ, ← pow_mul, ← pow_mul, show 66 * 13 = 91 * 9 + 13 * 3 by norm_num, pow_add,
        pow_mul, h91, one_pow, one_mul]
    exact OMA.x286w3_core ρ hρ hG x y hx hy hg v hv h7 hgv hw τ (ζ ^ 13) hω hτω σ hσc hσg
