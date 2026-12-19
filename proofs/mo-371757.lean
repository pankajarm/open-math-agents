import OMAStatements.S_mo_371757

open OMA.S_mo_371757 Polynomial

theorem W46_cartier {R : Type*} [CommRing R] [IsDomain R] (a : R) (ha : a ≠ 0) (J : Ideal R) :
    CartierScaling a J := by
  let σ : R[X] →ₐ[R] R[X] := Polynomial.aeval (C a * X)
  have hσ : ∀ p : R[X], ∀ n, (σ p).coeff n = p.coeff n * a ^ n := by
    intro p n
    show (aeval (C a * X) p).coeff n = _
    rw [← Polynomial.comp_eq_aeval, Polynomial.comp_C_mul_X_coeff]
  have hmem : ∀ p : reesAlgebra J, σ p.val ∈ reesAlgebra (Ideal.span ({a} : Set R) * J) := by
    intro p
    rw [mem_reesAlgebra_iff]
    intro n
    rw [hσ, mul_pow, Ideal.span_singleton_pow, mul_comm]
    exact Ideal.mul_mem_mul ((mem_reesAlgebra_iff J _).mp p.property n)
      (Ideal.mem_span_singleton_self _)
  let φ : reesAlgebra J →ₐ[R] reesAlgebra (Ideal.span ({a} : Set R) * J) :=
    (σ.comp (reesAlgebra J).val).codRestrict _ hmem
  have hφ : ∀ p : reesAlgebra J, (φ p).val = σ p.val := fun p => rfl
  have hinj : Function.Injective φ := by
    intro p q hpq
    apply Subtype.ext
    ext n
    have := congrArg (fun r : reesAlgebra (Ideal.span ({a} : Set R) * J) => r.val.coeff n) hpq
    simp only [hφ, hσ] at this
    exact mul_right_cancel₀ (pow_ne_zero n ha) this
  have hsurj : Function.Surjective φ := by
    intro yy
    have hz : ∀ n, ∃ z ∈ J ^ n, a ^ n * z = yy.val.coeff n := by
      intro n
      have := (mem_reesAlgebra_iff _ _).mp yy.property n
      rw [mul_pow, Ideal.span_singleton_pow, Ideal.mem_span_singleton_mul] at this
      exact this
    choose z hzJ hzeq using hz
    let p : R[X] := ∑ n ∈ yy.val.support, monomial n (z n)
    have hpc : ∀ m, p.coeff m = z m := by
      intro m
      simp only [p, finsetSum_coeff, coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [mem_support_iff, not_not] at h
        have := hzeq m
        rw [h] at this
        exact ((mul_eq_zero.mp this).resolve_left (pow_ne_zero m ha)).symm
    have hp : p ∈ reesAlgebra J := by
      rw [mem_reesAlgebra_iff]; intro m; rw [hpc]; exact hzJ m
    refine ⟨⟨p, hp⟩, ?_⟩
    apply Subtype.ext
    ext m
    rw [hφ, hσ, hpc, mul_comm, hzeq]
  refine ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, ?_⟩
  intro p n
  show (φ p).val.coeff n = _
  rw [hφ, hσ]

lemma W46_center (k : Type*) [Field k] : center k = Ideal.span {x k * y k, y k ^ 2} := by
  apply le_antisymm
  · rw [center, line, origin, Ideal.mul_le]
    intro r hr s hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨d, e, rfl⟩ := Ideal.mem_span_pair.mp hs
    rw [Ideal.mem_span_pair]
    exact ⟨c * d, c * e, by ring⟩
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl | rfl
    · rw [mul_comm]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.subset_span (by simp))
    · rw [pow_two]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.subset_span (by simp))

lemma W46_coeff_mul_dvd {k : Type*} [Field k] {u v : Polynomial k} {a b : ℕ}
    (hu : (X : Polynomial k) ^ a ∣ u) (hv : (X : Polynomial k) ^ b ∣ v) :
    (u * v).coeff (a + b) = u.coeff a * v.coeff b := by
  obtain ⟨u', rfl⟩ := hu
  obtain ⟨v', rfl⟩ := hv
  rw [show (X : Polynomial k) ^ a * u' * (X ^ b * v') = X ^ (a + b) * (u' * v') by ring]
  have e1 := Polynomial.coeff_X_pow_mul (u' * v') (a + b) 0
  have e2 := Polynomial.coeff_X_pow_mul u' a 0
  have e3 := Polynomial.coeff_X_pow_mul v' b 0
  rw [zero_add] at e1 e2 e3
  rw [e1, e2, e3, Polynomial.mul_coeff_zero]

noncomputable def W46_ψ {k : Type*} [Field k] (ev : Plane k →+* Polynomial k)
    (p : reesAlgebra (center k)) : Polynomial k :=
  ∑ n ∈ p.val.support, Polynomial.monomial n ((ev (p.val.coeff n)).coeff (2 * n))

lemma W46_ψ_coeff {k : Type*} [Field k] (ev : Plane k →+* Polynomial k)
    (p : reesAlgebra (center k)) (m : ℕ) :
    (W46_ψ ev p).coeff m = (ev (p.val.coeff m)).coeff (2 * m) := by
  unfold W46_ψ
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero, Polynomial.coeff_zero]

noncomputable def W46_ψhom {k : Type*} [Field k] (ev : Plane k →+* Polynomial k)
    (hev : ∀ n, ∀ g ∈ center k ^ n, (X : Polynomial k) ^ (2 * n) ∣ ev g) :
    reesAlgebra (center k) →+* Polynomial k where
  toFun := W46_ψ ev
  map_one' := by
    ext m
    rw [W46_ψ_coeff]
    show (ev ((1 : Polynomial (Plane k)).coeff m)).coeff (2 * m) = (1 : Polynomial k).coeff m
    rw [Polynomial.coeff_one, Polynomial.coeff_one]
    split_ifs with h1
    · subst h1; simp
    · simp
  map_mul' := by
    intro p q
    ext m
    rw [W46_ψ_coeff, Polynomial.coeff_mul]
    show (ev ((p.val * q.val).coeff m)).coeff (2 * m) = _
    rw [Polynomial.coeff_mul, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [W46_ψ_coeff, W46_ψ_coeff, map_mul, ← hij, mul_add]
    exact W46_coeff_mul_dvd (hev _ _ ((mem_reesAlgebra_iff _ _).mp p.property _))
      (hev _ _ ((mem_reesAlgebra_iff _ _).mp q.property _))
  map_zero' := by
    ext m
    rw [W46_ψ_coeff]
    simp
  map_add' := by
    intro p q
    ext m
    rw [W46_ψ_coeff, Polynomial.coeff_add, W46_ψ_coeff, W46_ψ_coeff]
    show (ev ((p.val + q.val).coeff m)).coeff (2 * m) = _
    rw [Polynomial.coeff_add, map_add, Polynomial.coeff_add]

lemma W46_ψhom_coeff {k : Type*} [Field k] (ev : Plane k →+* Polynomial k)
    (hev : ∀ n, ∀ g ∈ center k ^ n, (X : Polynomial k) ^ (2 * n) ∣ ev g)
    (p : reesAlgebra (center k)) (m : ℕ) :
    (W46_ψhom ev hev p).coeff m = (ev (p.val.coeff m)).coeff (2 * m) :=
  W46_ψ_coeff ev p m

lemma W46_hev {k : Type*} [Field k] (ev : Plane k →+* Polynomial k)
    (h1 : ev (x k * y k) ∈ Ideal.span {(X : Polynomial k) ^ 2})
    (h2 : ev (y k ^ 2) ∈ Ideal.span {(X : Polynomial k) ^ 2}) :
    ∀ n, ∀ g ∈ center k ^ n, (X : Polynomial k) ^ (2 * n) ∣ ev g := by
  intro n g hg
  have hle : Ideal.map ev (center k) ≤ Ideal.span {(X : Polynomial k) ^ 2} := by
    rw [W46_center, Ideal.map_span, Ideal.span_le]
    rintro z ⟨w, hw, rfl⟩
    rcases hw with rfl | rfl
    · exact h1
    · exact h2
  have hmem : ev g ∈ Ideal.map ev (center k ^ n) := Ideal.mem_map_of_mem _ hg
  rw [Ideal.map_pow] at hmem
  have := Ideal.pow_right_mono hle n hmem
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul] at this
  exact this

lemma W46_origin {k : Type*} [Field k] (r : Plane k) :
    r ∈ origin k ↔ (r.coeff 0).coeff 0 = 0 := by
  constructor
  · intro hr
    let κ : Plane k →+* k := (Polynomial.constantCoeff).comp Polynomial.constantCoeff
    have hle : origin k ≤ RingHom.ker κ := by
      rw [origin, Ideal.span_le]
      intro z hz
      rcases hz with rfl | rfl
      · simp [κ, x]
      · simp [κ, y]
    have := hle hr
    simpa [κ] using this
  · intro hr
    rw [origin, Ideal.mem_span_pair]
    refine ⟨r.divX, C (r.coeff 0).divX, ?_⟩
    have e1 := Polynomial.X_mul_divX_add r
    have e2 := Polynomial.X_mul_divX_add (r.coeff 0)
    rw [hr, map_zero, add_zero] at e2
    rw [x, y]
    calc r.divX * X + C (r.coeff 0).divX * C X = X * r.divX + C (X * (r.coeff 0).divX) := by
          rw [map_mul]; ring
      _ = r := by rw [e2, e1]

lemma W46_contract {k : Type*} [Field k] (ev : Plane k →+* Polynomial k)
    (hev : ∀ n, ∀ g ∈ center k ^ n, (X : Polynomial k) ^ (2 * n) ∣ ev g)
    (h0 : ∀ r, (ev r).coeff 0 = (r.coeff 0).coeff 0) :
    (RingHom.ker (W46_ψhom ev hev)).comap (algebraMap (Plane k) (reesAlgebra (center k))) =
      origin k := by
  ext r
  rw [Ideal.mem_comap, RingHom.mem_ker, W46_origin, ← h0]
  constructor
  · intro h
    have := congrArg (fun q => Polynomial.coeff q 0) h
    simp only [W46_ψhom_coeff, Polynomial.coeff_zero] at this
    simpa using this
  · intro h
    ext m
    rw [W46_ψhom_coeff, Polynomial.coeff_zero]
    show (ev ((C r : Polynomial (Plane k)).coeff m)).coeff (2 * m) = 0
    rw [Polynomial.coeff_C]
    split_ifs with hm
    · subst hm; simpa using h
    · simp

lemma W46_point {k : Type*} [Field k] (ev : Plane k →+* Polynomial k)
    (hev : ∀ n, ∀ g ∈ center k ^ n, (X : Polynomial k) ^ (2 * n) ∣ ev g)
    (hy2 : ev (y k ^ 2) = X ^ 2) :
    IsBlowupPoint (RingHom.ker (W46_ψhom ev hev)) := by
  refine ⟨RingHom.ker_isPrime _, ?_, ?_⟩
  · intro p hp n
    rw [RingHom.mem_ker] at hp ⊢
    ext m
    rw [W46_ψhom_coeff, Polynomial.coeff_zero]
    show (ev ((monomial n (p.val.coeff n)).coeff m)).coeff (2 * m) = 0
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h
      have := congrArg (fun q => Polynomial.coeff q n) hp
      simpa only [W46_ψhom_coeff, Polynomial.coeff_zero] using this
    · simp
  · have hmem : monomial 1 (y k ^ 2) ∈ reesAlgebra (center k) := by
      rw [reesAlgebra.monomial_mem, pow_one, W46_center]
      exact Ideal.subset_span (by simp)
    refine ⟨⟨_, hmem⟩, 1, one_pos, ?_⟩
    rw [RingHom.mem_ker]
    intro h
    have := congrArg (fun q => Polynomial.coeff q 1) h
    simp only [W46_ψhom_coeff, Polynomial.coeff_zero] at this
    have e : (component (⟨_, hmem⟩ : reesAlgebra (center k)) 1).val.coeff 1 = y k ^ 2 := by
      show (monomial 1 ((monomial 1 (y k ^ 2)).coeff 1)).coeff 1 = _
      simp
    rw [e, hy2] at this
    simp at this

theorem OMA.solution : type_of% @OMA.S_mo_371757.main := by
  refine ⟨fun R _ _ a ha J => W46_cartier a ha J, ?_⟩
  intro k _
  have hyne : y k ≠ 0 := Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero
  refine ⟨W46_center k, ?_, W46_cartier (y k) hyne (origin k), ?_⟩
  · apply le_antisymm
    · have hp : (line k).IsPrime := by
        rw [line, Ideal.span_singleton_prime hyne]
        exact Polynomial.prime_C_iff.mpr Polynomial.prime_X
      calc (center k).radical ≤ (line k).radical := Ideal.radical_mono Ideal.mul_le_left
        _ = line k := hp.radical
    · rw [line, Ideal.span_le, Set.singleton_subset_iff]
      exact ⟨2, by rw [W46_center]; exact Ideal.subset_span (by simp)⟩
  · let ev0 : Plane k →+* Polynomial k := Polynomial.evalRingHom 0
    let ev1 : Plane k →+* Polynomial k := Polynomial.evalRingHom X
    have hev0 := W46_hev ev0 (by simp [ev0, x, y]) (by simp [ev0, y])
    have hev1 := W46_hev ev1 (by simp [ev1, x, y, ← pow_two]) (by simp [ev1, y])
    have h00 : ∀ r, (ev0 r).coeff 0 = (r.coeff 0).coeff 0 := by
      intro r; simp [ev0, Polynomial.coeff_zero_eq_eval_zero]
    have h01 : ∀ r, (ev1 r).coeff 0 = (r.coeff 0).coeff 0 := by
      intro r
      have e1 := Polynomial.X_mul_divX_add r
      have : (ev1 r).coeff 0 = (ev1 (X * divX r + C (coeff r 0))).coeff 0 := by rw [e1]
      rw [this, map_add, map_mul, Polynomial.coeff_add, Polynomial.mul_coeff_zero]
      simp [ev1]
    refine ⟨RingHom.ker (W46_ψhom ev0 hev0), RingHom.ker (W46_ψhom ev1 hev1),
      W46_point ev0 hev0 (by simp [ev0, y]), W46_point ev1 hev1 (by simp [ev1, y]), ?_,
      W46_contract ev0 hev0 h00, W46_contract ev1 hev1 h01⟩
    have hmem : monomial 1 (x k * y k) ∈ reesAlgebra (center k) := by
      rw [reesAlgebra.monomial_mem, pow_one, W46_center]
      exact Ideal.subset_span (by simp)
    intro hPQ
    have hin : (⟨_, hmem⟩ : reesAlgebra (center k)) ∈ RingHom.ker (W46_ψhom ev0 hev0) := by
      rw [RingHom.mem_ker]
      ext m
      rw [W46_ψhom_coeff, Polynomial.coeff_zero]
      show (ev0 ((monomial 1 (x k * y k)).coeff m)).coeff (2 * m) = 0
      rw [Polynomial.coeff_monomial]
      split_ifs <;> simp [ev0, x]
    rw [hPQ, RingHom.mem_ker] at hin
    have := congrArg (fun q => Polynomial.coeff q 1) hin
    simp only [W46_ψhom_coeff, Polynomial.coeff_zero] at this
    have e : (⟨_, hmem⟩ : reesAlgebra (center k)).val.coeff 1 = x k * y k := by
      show (monomial 1 (x k * y k)).coeff 1 = _
      simp
    rw [e] at this
    simp [ev1, x, y, ← pow_two] at this
