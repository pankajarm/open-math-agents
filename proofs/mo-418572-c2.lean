import OMAStatements.S_mo_418572_c2

/-!
# Proof of `mo-418572-c2` (A question related to R[x] over a PID — complete edition)

Credit: @pankajarm; reusing the Question 1 proof of @CydeWeys (PR 97481) and @asieke (PR 145140)
for the first conjunct.
-/

open OMA.S_mo_418572_c2 Polynomial

section Part1

private theorem oma_torsion_aux {R : Type} [CommRing R] [IsDomain R]
    (I : Ideal R[X]) (h : R[X]) (hI : h ∈ I) (h0 : h ≠ 0)
    (N : Submodule R (R[X] ⧸ I))
    (hN : ∀ i < h.natDegree, Ideal.Quotient.mkₐ R I (X ^ i) ∈ N) :
    ∀ d : ℕ, ∀ p : R[X], p.natDegree = d →
      ∃ k : ℕ, h.leadingCoeff ^ k • Ideal.Quotient.mkₐ R I p ∈ N := by
  have ha : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h0
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hp
  by_cases hp0 : p = 0
  · exact ⟨0, by simp [hp0]⟩
  by_cases hlt : d < h.natDegree
  · refine ⟨0, ?_⟩
    rw [pow_zero, one_smul, p.as_sum_range' h.natDegree (hp ▸ hlt), map_sum]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (hN i (Finset.mem_range.mp hi))
  push Not at hlt
  set m := d - h.natDegree
  set P := C h.leadingCoeff * p
  set Q := C p.leadingCoeff * X ^ m * h
  have hQI : Q ∈ I := Ideal.mul_mem_left _ _ hI
  have hmk : h.leadingCoeff • Ideal.Quotient.mkₐ R I p = Ideal.Quotient.mkₐ R I (P - Q) := by
    rw [map_sub, ← map_smul, smul_eq_C_mul]
    have : Ideal.Quotient.mkₐ R I Q = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hQI
    rw [this, sub_zero]
  by_cases hq0 : P - Q = 0
  · exact ⟨1, by rw [pow_one, hmk, hq0, map_zero]; exact N.zero_mem⟩
  have hP0 : P ≠ 0 := mul_ne_zero (by simpa using ha) hp0
  have hPd : P.natDegree = d := by
    simp [P, natDegree_C_mul ha, hp]
  have hQd : Q.natDegree = d := by
    have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
    simp only [Q]
    rw [natDegree_mul (by simp [hc]) h0, natDegree_C_mul_X_pow _ _ hc]
    omega
  have hdeg : (P - Q).degree < P.degree := by
    apply degree_sub_lt_left
    · have hQ0 : Q ≠ 0 := by
        have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
        exact mul_ne_zero (mul_ne_zero (by simpa using hc) (pow_ne_zero _ X_ne_zero)) h0
      rw [degree_eq_natDegree hP0, degree_eq_natDegree hQ0, hPd, hQd]
    · exact hP0
    · simp only [P, Q, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
      ring
  have hlt2 : (P - Q).natDegree < d := hPd ▸ natDegree_lt_natDegree hq0 hdeg
  obtain ⟨k, hk⟩ := ih _ hlt2 (P - Q) rfl
  refine ⟨k + 1, ?_⟩
  rw [pow_succ, mul_smul, hmk]
  exact hk

private theorem oma_rank_le {R : Type} [CommRing R] [IsDomain R]
    (I : Ideal R[X]) (h : R[X]) (hI : h ∈ I) (h0 : h ≠ 0) :
    Module.rank R (R[X] ⧸ I) ≤ h.natDegree := by
  set N : Submodule R (R[X] ⧸ I) :=
    Submodule.span R (Set.range fun i : Fin h.natDegree => Ideal.Quotient.mkₐ R I (X ^ (i : ℕ)))
  have hN : ∀ i < h.natDegree, Ideal.Quotient.mkₐ R I (X ^ i) ∈ N :=
    fun i hi => Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hq : Module.rank R ((R[X] ⧸ I) ⧸ N) = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I y
    obtain ⟨k, hk⟩ := oma_torsion_aux I h hI h0 N hN _ p rfl
    refine ⟨h.leadingCoeff ^ k, pow_ne_zero _ (leadingCoeff_ne_zero.mpr h0), ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hk
  have hNr : Module.rank R N ≤ h.natDegree := by
    refine (rank_span_le _).trans ?_
    refine Cardinal.mk_range_le.trans ?_
    simp
  rw [← rank_quotient_add_rank_of_isDomain N, hq, zero_add]
  exact hNr

private lemma part1 :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
      (I : Ideal (Polynomial R)), I ≠ ⊥ → Module.Free R (Polynomial R ⧸ I) →
      ∃ f : Polynomial R, f.Monic ∧ I = Ideal.span {f} := by
  intro R _ _ _ I hI hfree
  obtain ⟨h, hhI, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hrk := oma_rank_le I h hhI h0
  have : Module.Finite R (R[X] ⧸ I) :=
    Module.rank_lt_aleph0_iff.mp (hrk.trans_lt (Cardinal.natCast_lt_aleph0))
  set x := Ideal.Quotient.mkₐ R I X
  set f := (Algebra.lmul R (R[X] ⧸ I) x).charpoly with hf
  have hfm : f.Monic := LinearMap.charpoly_monic _
  have hfd : f.natDegree = Module.finrank R (R[X] ⧸ I) := LinearMap.charpoly_natDegree _
  have hmk : ∀ q : R[X], aeval x q = Ideal.Quotient.mkₐ R I q := by
    intro q
    rw [aeval_algHom_apply, aeval_X_left_apply]
  have hfI : f ∈ I := by
    have h1 := LinearMap.aeval_self_charpoly (Algebra.lmul R (R[X] ⧸ I) x)
    rw [← hf, aeval_algHom_apply] at h1
    have h2 := congrArg (fun g => g 1) h1
    simp only [hmk, LinearMap.zero_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h2
    exact h2
  have hrk' : Module.rank R (R[X] ⧸ I) = Module.finrank R (R[X] ⧸ I) :=
    (Module.finrank_eq_rank R _).symm
  refine ⟨f, hfm, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hfI)⟩
  intro p hp
  rw [Ideal.mem_span_singleton, ← modByMonic_eq_zero_iff_dvd hfm]
  by_contra hne
  have hmem : p %ₘ f ∈ I := by
    rw [modByMonic_eq_sub_mul_div p f]
    exact I.sub_mem hp (I.mul_mem_right _ hfI)
  have h3 := oma_rank_le I _ hmem hne
  have h4 : (p %ₘ f).natDegree < f.natDegree :=
    natDegree_lt_natDegree hne (degree_modByMonic_lt p hfm)
  rw [hrk', Nat.cast_le] at h3
  omega

end Part1

section Part2

private lemma irreducible_X_of_isDomain {R : Type} [CommRing R] [IsDomain R] :
    Irreducible (X : R[X]) := by
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨q, hq⟩ := hu.exists_right_inv
    have h0 := congrArg (eval 0) hq
    simp at h0
  · intro p q hpq
    have hp0 : p ≠ 0 := by
      intro h; subst h; simp at hpq
    have hq0 : q ≠ 0 := by
      intro h; subst h; simp at hpq
    have hdeg : p.natDegree + q.natDegree = 1 := by
      have := congrArg natDegree hpq
      rw [natDegree_X, natDegree_mul hp0 hq0] at this
      exact this.symm
    rcases (by omega : p.natDegree = 0 ∨ q.natDegree = 0) with hp_deg | hq_deg
    · left
      have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp_deg
      have h1 := congrArg (fun r : R[X] => r.coeff 1) hpq
      rw [hpC, coeff_X_one, coeff_C_mul] at h1
      rw [hpC, isUnit_C, isUnit_iff_exists_inv]
      exact ⟨q.coeff 1, h1.symm⟩
    · right
      have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq_deg
      have h1 := congrArg (fun r : R[X] => r.coeff 1) hpq
      rw [hqC, coeff_X_one, mul_comm, coeff_C_mul] at h1
      rw [hqC, isUnit_C, isUnit_iff_exists_inv]
      exact ⟨p.coeff 1, h1.symm⟩

private lemma part2 :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R],
      ¬ IsField R →
      ∃ (f : Polynomial R) (i : ℕ),
        Irreducible f ∧ 1 ≤ i ∧
        let A := Polynomial R ⧸ Ideal.span {f ^ i}
        Module.Free R A ∧ Module.Finite R A ∧
        ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (_ : Module A M),
          IsScalarTower R A M ∧
          Module.Free R M ∧ Module.Finite R M ∧
          IsIndecomposableModule A M ∧
          (∀ m₀ : M, Submodule.span A {m₀} ≠ ⊤) ∧
          (∀ (j : ℕ) (hj : j ≤ i),
            letI : Module A (Polynomial R ⧸ Ideal.span {f ^ j}) :=
              Module.compHom (Polynomial R ⧸ Ideal.span {f ^ j})
                (Ideal.Quotient.factor
                  (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow f hj)))
            IsEmpty (M ≃ₗ[A] Polynomial R ⧸ Ideal.span {f ^ j})) := by
  intro R _ _ _ hnotfield
  have hex_pi : ∃ π : R, π ≠ 0 ∧ ¬ IsUnit π := by
    by_contra hall
    push Not at hall
    apply hnotfield
    refine ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
    exact (hall a ha).exists_right_inv
  obtain ⟨π, hπ0, hπ_nu⟩ := hex_pi
  refine ⟨X, 2, irreducible_X_of_isDomain, by omega, ?_⟩
  let I : Ideal R[X] := Ideal.span {(X : R[X]) ^ 2}
  let A := R[X] ⧸ I
  have hkill_pair : ∀ p ∈ I, (p.coeff 0, p.coeff 1) = (0, 0) := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    ext <;> simp [coeff_X_pow_mul']
  let toPairAdd : R[X] →+ R × R :=
    { toFun := fun p => (p.coeff 0, p.coeff 1)
      map_zero' := by simp
      map_add' := fun p q => by simp }
  let toAAdd : A →+ R × R :=
    QuotientAddGroup.lift I.toAddSubgroup toPairAdd (fun p hp => hkill_pair p hp)
  let toA : A →ₗ[R] R × R :=
    { toFun := toAAdd
      map_add' := toAAdd.map_add
      map_smul' := fun r a => by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        change toAAdd (Ideal.Quotient.mk I (r • p)) = r • toAAdd (Ideal.Quotient.mk I p)
        change ((r • p).coeff 0, (r • p).coeff 1) = (r * p.coeff 0, r * p.coeff 1)
        simp }
  let invA : R × R →ₗ[R] A :=
    { toFun := fun v => Ideal.Quotient.mk I (C v.1 + C v.2 * X)
      map_add' := fun u v => by
        change Ideal.Quotient.mk I (C (u.1 + v.1) + C (u.2 + v.2) * X) =
          Ideal.Quotient.mk I (C u.1 + C u.2 * X) + Ideal.Quotient.mk I (C v.1 + C v.2 * X)
        rw [← map_add]
        congr 1
        simp only [map_add, add_mul]
        ring
      map_smul' := fun r v => by
        change Ideal.Quotient.mk I (C (r * v.1) + C (r * v.2) * X) =
          r • Ideal.Quotient.mk I (C v.1 + C v.2 * X)
        change Ideal.Quotient.mk I (C (r * v.1) + C (r * v.2) * X) =
          Ideal.Quotient.mk I (r • (C v.1 + C v.2 * X))
        congr 1
        simp only [smul_eq_C_mul, map_mul, mul_add, mul_assoc] }
  have htoA_mk : ∀ p : R[X], toA (Ideal.Quotient.mk I p) = (p.coeff 0, p.coeff 1) :=
    fun _ => rfl
  have hrightA : toA.comp invA = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨u, v⟩
    change toA (Ideal.Quotient.mk I (C u + C v * X)) = (u, v)
    rw [htoA_mk]
    ext <;> simp
  have hleftA : invA.comp toA = LinearMap.id := by
    apply LinearMap.ext
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk I (C (p.coeff 0) + C (p.coeff 1) * X) = Ideal.Quotient.mk I p
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-p.divX.divX, ?_⟩
    ext k
    match k with
    | 0 => simp
    | 1 => simp [coeff_X_pow_mul']
    | m + 2 =>
      have h1 : (C (p.coeff 0) + C (p.coeff 1) * X - p).coeff (m + 2) = -p.coeff (m + 2) := by
        simp
      have h2 : (X ^ 2 * (-p.divX.divX)).coeff (m + 2) = -p.coeff (m + 2) := by
        rw [mul_neg, coeff_neg, coeff_X_pow_mul, coeff_divX, coeff_divX]
      rw [h1, h2]
  let eA : A ≃ₗ[R] R × R := LinearEquiv.ofLinearMap toA invA hrightA hleftA
  have hfreeA : Module.Free R A := Module.Free.of_equiv eA.symm
  have hfinA : Module.Finite R A := Module.Finite.equiv eA.symm
  have ha_rep : ∀ a : A, ∃ c d : R, a = Ideal.Quotient.mk I (C c + C d * X) := by
    intro a
    refine ⟨(eA a).1, (eA a).2, ?_⟩
    have h := eA.symm_apply_apply a
    exact h.symm
  let T : Module.End R (R × R) :=
    { toFun := fun v => (π * v.2, 0)
      map_add' := fun u v => by ext <;> simp [mul_add]
      map_smul' := fun r v => by ext <;> simp [mul_left_comm] }
  have hT2 : T ^ 2 = 0 := by
    apply LinearMap.ext
    rintro ⟨u, v⟩
    simp [pow_two, T]
  let φ : R[X] →ₐ[R] Module.End R (R × R) := aeval T
  have hφ_kill : ∀ p ∈ I, φ p = 0 := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    rw [map_mul, map_pow, aeval_X, hT2, zero_mul]
  let ψ : A →ₐ[R] Module.End R (R × R) := Ideal.Quotient.liftₐ I φ hφ_kill
  let instModA : Module A (R × R) := Module.compHom (R × R) ψ.toRingHom
  let _ : Module A (R × R) := instModA
  have htower : IsScalarTower R A (R × R) :=
    ⟨fun r a m => by
      change (ψ (r • a)) m = r • (ψ a) m
      rw [map_smul]
      rfl⟩
  have hsmul_lin : ∀ (c d u v : R),
      (Ideal.Quotient.mk I (C c + C d * X) : A) • (u, v) = (c * u + d * π * v, c * v) := by
    intro c d u v
    change (ψ (Ideal.Quotient.mk I (C c + C d * X))) (u, v) = (c * u + d * π * v, c * v)
    have hψ : ψ (Ideal.Quotient.mk I (C c + C d * X)) =
        algebraMap R (Module.End R (R × R)) c +
          algebraMap R (Module.End R (R × R)) d * T := by
      change φ (C c + C d * X) = _
      simp [φ]
    rw [hψ]
    ext
    · change c * u + d * (π * v) = c * u + d * π * v
      ring
    · change c * v + d * 0 = c * v
      ring
  have hsmul_X : ∀ (u v : R),
      (Ideal.Quotient.mk I (X : R[X]) : A) • (u, v) = (π * v, 0) := by
    intro u v
    have hX : (X : R[X]) = C 0 + C 1 * X := by simp
    rw [hX, hsmul_lin]
    simp
  have hindec : IsIndecomposableModule A (R × R) := by
    refine ⟨inferInstance, fun U V hcompl => ?_⟩
    let e : (R × R) →ₗ[A] (R × R) := U.subtype.comp (U.projectionOnto V hcompl)
    have he_idem : ∀ m : R × R, e (e m) = e m := fun m => by
      change (U.projectionOnto V hcompl (U.projectionOnto V hcompl m : R × R) : R × R) =
        (U.projectionOnto V hcompl m : R × R)
      rw [Submodule.projectionOnto_apply_left hcompl]
    have he_U : ∀ u ∈ U, e u = u := fun u hu => by
      change (U.projectionOnto V hcompl (⟨u, hu⟩ : U) : R × R) = u
      rw [Submodule.projectionOnto_apply_left hcompl ⟨u, hu⟩]
    have he_V : ∀ v ∈ V, e v = 0 := fun v hv => by
      change (U.projectionOnto V hcompl (⟨v, hv⟩ : V) : R × R) = 0
      rw [Submodule.projectionOnto_apply_right hcompl ⟨v, hv⟩]
      rfl
    have he_Rsmul : ∀ (c : R) (m : R × R), e (c • m) = c • e m := fun c m => by
      have h1 : c • m = (algebraMap R A c) • m := (algebraMap_smul A c m).symm
      have h2 : c • e m = (algebraMap R A c) • e m := (algebraMap_smul A c (e m)).symm
      rw [h1, h2, e.map_smul]
    let p := (e (1, 0)).1
    let q := (e (1, 0)).2
    let r := (e (0, 1)).1
    let s := (e (0, 1)).2
    have he_apply : ∀ u v : R, e (u, v) = (u * p + v * r, u * q + v * s) := by
      intro u v
      have hsplit : (u, v) = u • (1, 0) + v • (0, 1) := by ext <;> simp
      rw [hsplit, map_add, he_Rsmul, he_Rsmul]
      ext <;> simp [p, q, r, s]
    let xBar : A := Ideal.Quotient.mk I X
    have hq0 : q = 0 := by
      have h1 := e.map_smul xBar (1, 0)
      rw [hsmul_X 1 0, mul_zero] at h1
      change e 0 = xBar • e (1, 0) at h1
      rw [map_zero] at h1
      have h2 : xBar • e (1, 0) = (π * q, 0) := hsmul_X p q
      rw [h2] at h1
      have hπq : π * q = 0 := (congrArg Prod.fst h1).symm
      exact (mul_eq_zero.mp hπq).resolve_left hπ0
    have hps : p = s := by
      have h1 := e.map_smul xBar (0, 1)
      rw [hsmul_X 0 1, mul_one] at h1
      have h2 : xBar • e (0, 1) = (π * s, 0) := hsmul_X r s
      rw [h2, he_apply π 0] at h1
      have hπps : π * p = π * s := by simpa using congrArg Prod.fst h1
      exact mul_left_cancel₀ hπ0 hπps
    have hp_idem : p * p = p := by
      have h1 := he_idem (1, 0)
      have h2 : e (1, 0) = (p, 0) := by ext <;> simp [p, q, hq0]
      rw [h2, he_apply p 0] at h1
      simpa using congrArg Prod.fst h1
    have hr_idem : r * p + p * r = r := by
      have h1 := he_idem (0, 1)
      have h2 : e (0, 1) = (r, p) := by ext <;> simp [r, s, hps]
      rw [h2, he_apply r p] at h1
      simpa using congrArg Prod.fst h1
    have hp01 : p = 0 ∨ p = 1 := by
      have hmul : p * (p - 1) = 0 := by rw [mul_sub, mul_one, hp_idem, sub_self]
      rcases mul_eq_zero.mp hmul with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases hp01 with hp0 | hp1
    · left
      have hr0 : r = 0 := by simpa [hp0] using hr_idem.symm
      ext m
      simp only [Submodule.mem_bot]
      refine ⟨fun hm => ?_, fun h0 => h0 ▸ U.zero_mem⟩
      rw [← he_U m hm, he_apply m.1 m.2, hp0, hq0, hr0, ← hps, hp0]
      ext <;> simp
    · right
      have hr0 : r = 0 := by
        have hrr : r + r = r := by simpa [hp1] using hr_idem
        have hsub := congrArg (fun z => z - r) hrr
        simpa using hsub
      ext m
      simp only [Submodule.mem_bot]
      refine ⟨fun hm => ?_, fun h0 => h0 ▸ V.zero_mem⟩
      have h0 := he_V m hm
      rw [he_apply m.1 m.2, hp1, hq0, hr0, ← hps, hp1] at h0
      ext
      · simpa using congrArg Prod.fst h0
      · simpa using congrArg Prod.snd h0
  have hnot_cyc : ∀ m₀ : R × R, Submodule.span A {m₀} ≠ ⊤ := by
    rintro ⟨u, v⟩ htop
    have h01 : (0, 1) ∈ Submodule.span A {((u, v) : R × R)} := by rw [htop]; trivial
    rw [Submodule.mem_span_singleton] at h01
    obtain ⟨a₁, ha₁⟩ := h01
    obtain ⟨c₁, d₁, rfl⟩ := ha_rep a₁
    rw [hsmul_lin] at ha₁
    have hcv : c₁ * v = 1 := congrArg Prod.snd ha₁
    have hv0 : v ≠ 0 := by
      intro hv; rw [hv, mul_zero] at hcv; exact zero_ne_one hcv
    have h10 : (1, 0) ∈ Submodule.span A {((u, v) : R × R)} := by rw [htop]; trivial
    rw [Submodule.mem_span_singleton] at h10
    obtain ⟨a₂, ha₂⟩ := h10
    obtain ⟨c₂, d₂, rfl⟩ := ha_rep a₂
    rw [hsmul_lin] at ha₂
    have hc₂v : c₂ * v = 0 := congrArg Prod.snd ha₂
    have hc₂0 : c₂ = 0 := (mul_eq_zero.mp hc₂v).resolve_right hv0
    have hfst : c₂ * u + d₂ * π * v = 1 := congrArg Prod.fst ha₂
    rw [hc₂0, zero_mul, zero_add] at hfst
    have hunit : π * (d₂ * v) = 1 := by
      calc
        π * (d₂ * v) = d₂ * π * v := by ring
        _ = 1 := hfst
    exact hπ_nu (isUnit_iff_exists_inv.mpr ⟨d₂ * v, hunit⟩)
  refine ⟨hfreeA, hfinA, R × R, inferInstance, inferInstance, instModA, htower,
    inferInstance, inferInstance, hindec, hnot_cyc, fun j hj => ?_⟩
  let _ : Module A (R[X] ⧸ Ideal.span {(X : R[X]) ^ j}) :=
    Module.compHom (R[X] ⧸ Ideal.span {(X : R[X]) ^ j})
      (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow X hj)))
  refine ⟨fun e => ?_⟩
  apply hnot_cyc (e.symm 1)
  rw [eq_top_iff]
  intro m _
  rw [Submodule.mem_span_singleton]
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (e m)
  refine ⟨Ideal.Quotient.mk I p, ?_⟩
  apply e.injective
  rw [map_smul, e.apply_symm_apply]
  change (Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow X hj))
        (Ideal.Quotient.mk I p)) * 1 = e m
  rw [mul_one, Ideal.Quotient.factor_mk]
  exact hp

end Part2

theorem OMA.solution : type_of% @OMA.S_mo_418572_c2.main :=
  ⟨part1, part2⟩
