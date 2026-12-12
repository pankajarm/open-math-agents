import OMAStatements.S_mo_392026
import Mathlib

-- Credit: @pankajarm

namespace OMA.X392026

theorem poly_growth {K A : Type} [Field K] [CommRing A] [Algebra K A] {d s : ℕ}
    (g : MvPolynomial (Fin d) K →ₐ[K] A) (hg : g.toRingHom.Finite) (xs : Fin s → A) :
    ∃ (t E0 E : ℕ) (b : Fin t → A),
      (∃ q : Fin t → MvPolynomial (Fin d) K, (∀ k, (q k).totalDegree ≤ E0) ∧
          (1 : A) = ∑ k, g (q k) * b k) ∧
      (∀ (D : ℕ) (i : Fin s) (a : A),
        (∃ q : Fin t → MvPolynomial (Fin d) K, (∀ k, (q k).totalDegree ≤ D) ∧
          a = ∑ k, g (q k) * b k) →
        (∃ q : Fin t → MvPolynomial (Fin d) K, (∀ k, (q k).totalDegree ≤ D + E) ∧
          xs i * a = ∑ k, g (q k) * b k)) := by
  classical
  letI : Algebra (MvPolynomial (Fin d) K) A := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin d) K) A := hg
  obtain ⟨t, b, hb⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin d) K) (M := A)
  have hrep : ∀ a : A, ∃ c : Fin t → MvPolynomial (Fin d) K, a = ∑ k, g (c k) * b k := by
    intro a
    have : a ∈ Submodule.span (MvPolynomial (Fin d) K) (Set.range b) := by rw [hb]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp this
    exact ⟨c, by rw [← hc]; rfl⟩
  choose c hc using fun (i : Fin s) (k : Fin t) => hrep (xs i * b k)
  obtain ⟨c0, hc0⟩ := hrep 1
  refine ⟨t, ∑ k, (c0 k).totalDegree, ∑ i, ∑ k, ∑ k', (c i k k').totalDegree, b,
    ⟨c0, fun k => Finset.single_le_sum (f := fun k => (c0 k).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k), hc0⟩, ?_⟩
  rintro D i a ⟨q, hq, rfl⟩
  refine ⟨fun k' => ∑ k, q k * c i k k', fun k' => ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hq k) ?_)
    calc (c i k k').totalDegree ≤ ∑ k', (c i k k').totalDegree :=
          Finset.single_le_sum (f := fun k' => (c i k k').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k')
      _ ≤ ∑ k, ∑ k', (c i k k').totalDegree :=
          Finset.single_le_sum (f := fun k => ∑ k', (c i k k').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      _ ≤ ∑ i, ∑ k, ∑ k', (c i k k').totalDegree :=
          Finset.single_le_sum (f := fun i => ∑ k, ∑ k', (c i k k').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · calc xs i * ∑ k, g (q k) * b k = ∑ k, g (q k) * (xs i * b k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, ∑ k', g (q k * c i k k') * b k' := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [map_mul]; ring
      _ = ∑ k', g (∑ k, q k * c i k k') * b k' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [map_sum, Finset.sum_mul]

theorem dim_le_of_integral {P A : Type} [CommRing P] [CommRing A] (f : P →+* A)
    (hinj : Function.Injective f) (hint : f.IsIntegral) :
    ringKrullDim P ≤ ringKrullDim A := by
  letI := f.toAlgebra
  have : Algebra.IsIntegral P A := ⟨fun x => hint x⟩
  have key : ∀ p : LTSeries (PrimeSpectrum P), ∃ q : LTSeries (PrimeSpectrum A),
      q.length = p.length ∧ q.last.asIdeal.comap (algebraMap P A) = p.last.asIdeal := by
    intro p
    induction p using RelSeries.inductionOn' with
    | singleton x =>
      obtain ⟨Q, -, hQp, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal ⊥
        (Ideal.comap_bot_le_of_injective (algebraMap P A) hinj)
      exact ⟨RelSeries.singleton _ ⟨Q, hQp⟩, rfl, hQc⟩
    | snoc p x hx ih =>
      obtain ⟨q, hlen, hlast⟩ := ih
      obtain ⟨Q, hQge, hQp, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
        x.asIdeal q.last.asIdeal (by rw [hlast]; exact le_of_lt hx)
      have hlt : q.last < ⟨Q, hQp⟩ := by
        refine lt_of_le_of_ne hQge ?_
        intro h
        have h2 : p.last.asIdeal = x.asIdeal := by
          rw [← hlast, ← hQc, h]
        exact (ne_of_lt hx) (PrimeSpectrum.ext h2)
      exact ⟨q.snoc ⟨Q, hQp⟩ hlt, by simp [hlen], by simpa using hQc⟩
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  obtain ⟨q, hq, -⟩ := key p
  rw [← hq]
  exact le_iSup (fun q : LTSeries (PrimeSpectrum A) => (q.length : WithBot ℕ∞)) q

theorem growth_bound : ∀ (K : Type) [Field K] (s r : ℕ) (part : Fin s → Fin r)
    (M : Type) [AddCommGroup M] [Module (MvPolynomial (Fin s) K) M] [Module K M]
    [IsScalarTower K (MvPolynomial (Fin s) K) M]
    (l : ℕ) (m : Fin l → M),
    Submodule.span (MvPolynomial (Fin s) K) (Set.range m) = ⊤ →
    ∃ C : ℕ, ∀ (lam : Fin r → ℕ) (e : ℕ),
      Module.supportDim (MvPolynomial (Fin s) K) M ≤ e →
      Module.rank K (OMA.S_mo_392026.filt (K := K) part m lam) ≤
        ((C * (1 + ∑ i, lam i) ^ e : ℕ) : Cardinal) := by
  intro K _ s r part M _ _ _ _ l m hspan
  have hfinM : Module.Finite (MvPolynomial (Fin s) K) M :=
    ⟨by rw [← hspan]; exact Submodule.fg_span (Set.finite_range m)⟩
  by_cases hM : Subsingleton M
  · refine ⟨0, fun lam e _ => ?_⟩
    rw [rank_subsingleton']
    exact zero_le
  rw [not_subsingleton_iff_nontrivial] at hM
  set I := Module.annihilator (MvPolynomial (Fin s) K) M with hIdef
  have hI : I ≠ ⊤ := by
    rw [hIdef, Ne, Module.annihilator_eq_top_iff, not_subsingleton_iff_nontrivial]; exact hM
  have : Nontrivial (MvPolynomial (Fin s) K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  obtain ⟨d, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg K (MvPolynomial (Fin s) K ⧸ I)
  have hdim : ∀ e : ℕ, Module.supportDim (MvPolynomial (Fin s) K) M ≤ e → d ≤ e := by
    intro e he
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator] at he
    have h1 := dim_le_of_integral g.toRingHom hginj hgfin.to_isIntegral
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at h1
    have := h1.trans he
    exact_mod_cast this
  -- the maps psi_j
  let ψ : Fin l → ((MvPolynomial (Fin s) K ⧸ I) →ₗ[K] M) := fun j =>
    (Submodule.liftQ I (LinearMap.toSpanSingleton _ M (m j)) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact Module.mem_annihilator.mp hx (m j))).restrictScalars K
  have hψ : ∀ j (p : MvPolynomial (Fin s) K), ψ j (Ideal.Quotient.mk I p) = p • m j :=
    fun _ _ => rfl
  obtain ⟨t, E0, E, b, h1, hstep⟩ :=
    poly_growth g hgfin (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
  have hmono : ∀ (D D' : ℕ) (a : MvPolynomial (Fin s) K ⧸ I), D ≤ D' →
      (∃ q : Fin t → MvPolynomial (Fin d) K, (∀ k, (q k).totalDegree ≤ D) ∧
        a = ∑ k, g (q k) * b k) →
      (∃ q : Fin t → MvPolynomial (Fin d) K, (∀ k, (q k).totalDegree ≤ D') ∧
        a = ∑ k, g (q k) * b k) := by
    rintro D D' a hDD ⟨q, hq, ha⟩
    exact ⟨q, fun k => (hq k).trans hDD, ha⟩
  have hmon : ∀ (n : ℕ) (a : Fin s →₀ ℕ), ∑ i, a i = n →
      ∃ q : Fin t → MvPolynomial (Fin d) K, (∀ k, (q k).totalDegree ≤ E0 + E * n) ∧
        Ideal.Quotient.mk I (MvPolynomial.monomial a (1 : K)) = ∑ k, g (q k) * b k := by
    intro n
    induction n with
    | zero =>
      intro a ha
      have : a = 0 := by
        ext i
        exact (Finset.sum_eq_zero_iff.mp ha) i (Finset.mem_univ i)
      subst this
      rw [mul_zero, add_zero, MvPolynomial.monomial_zero', MvPolynomial.C_1, map_one]
      exact h1
    | succ n ih =>
      intro a ha
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => a i)
        (by rw [ha]; exact Nat.succ_ne_zero n)
      set a' := a - Finsupp.single i 1 with ha'
      have hab : a' + Finsupp.single i 1 = a :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
      have hsum : ∑ k, a' k = n := by
        have : ∑ k, ((a' + Finsupp.single i 1 : Fin s →₀ ℕ) k) = n + 1 := by rw [hab, ha]
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
          Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
        omega
      rw [← hab, MvPolynomial.monomial_add_single, pow_one, map_mul]
      obtain ⟨q, hq, hq'⟩ := hstep (E0 + E * n) i _ (ih a' hsum)
      exact ⟨q, fun k => (hq k).trans (by ring_nf; omega), (mul_comm _ _).trans hq'⟩
  refine ⟨l * (t * (E0 + E + 1) ^ d), fun lam e he => ?_⟩
  have hde := hdim e he
  set N := ∑ i, lam i with hN
  set D := E0 + E * N with hD
  let V := MvPolynomial.restrictTotalDegree (Fin d) K D
  let Γ : (Fin t → V) →ₗ[K] (MvPolynomial (Fin s) K ⧸ I) :=
    ∑ k, (LinearMap.mulRight K (b k)).comp (g.toLinearMap.comp (V.subtype.comp (LinearMap.proj k)))
  have hΓ : ∀ q, Γ q = ∑ k, g (q k : MvPolynomial (Fin d) K) * b k := by
    intro q; simp [Γ, LinearMap.sum_apply]
  let Λ : (Fin l → Fin t → V) →ₗ[K] M := ∑ j, (ψ j).comp (Γ.comp (LinearMap.proj j))
  have hΛ : ∀ Q, Λ Q = ∑ j, ψ j (Γ (Q j)) := by
    intro Q; simp [Λ, LinearMap.sum_apply]
  have hfilt : OMA.S_mo_392026.filt (K := K) part m lam ≤ LinearMap.range Λ := by
    unfold OMA.S_mo_392026.filt
    rw [Submodule.span_le]
    rintro v ⟨j, a, ha, rfl⟩
    have hdeg : ∑ k, a k ≤ N := by
      rw [hN, ← Finset.sum_fiberwise Finset.univ part (fun k => a k)]
      exact Finset.sum_le_sum fun i _ => ha i
    have hle : E0 + E * ∑ k, a k ≤ D := by
      rw [hD]; exact Nat.add_le_add_left (Nat.mul_le_mul_left E hdeg) E0
    obtain ⟨q, hq, hqa⟩ := hmono _ D _ hle (hmon _ a rfl)
    let q' : Fin t → V := fun k => ⟨q k, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hq k)⟩
    refine ⟨Pi.single j q', ?_⟩
    rw [hΛ, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, hΓ, ← hψ, hqa]
    · intro j' _ hj'
      rw [Pi.single_eq_of_ne hj', map_zero, map_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hV : Module.rank K V ≤ (((D + 1) ^ d : ℕ) : Cardinal) := by
    show Module.rank K (MvPolynomial.restrictSupport K
      {n : Fin d →₀ ℕ | (n.sum fun _ e => e) ≤ D}) ≤ _
    rw [← (MvPolynomial.basisRestrictSupport K _).mk_eq_rank'']
    let f : {n : Fin d →₀ ℕ | (n.sum fun _ e => e) ≤ D} → (Fin d → Fin (D + 1)) :=
      fun α i => ⟨α.1 i, by
        have h := α.2
        simp only [Set.mem_setOf_eq] at h
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
        have := Finset.single_le_sum (f := fun i => α.1 i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
        omega⟩
    have hf : Function.Injective f := by
      intro α β h
      apply Subtype.ext
      ext i
      have := congrArg (fun φ => (φ i : ℕ)) h
      simpa [f] using this
    calc Cardinal.mk _ ≤ Cardinal.mk (Fin d → Fin (D + 1)) := Cardinal.mk_le_of_injective hf
      _ = (((D + 1) ^ d : ℕ) : Cardinal) := by
        rw [Cardinal.mk_fintype, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hnat : l * (t * (D + 1) ^ d) ≤ l * (t * (E0 + E + 1) ^ d) * (1 + N) ^ e := by
    have h2 : D + 1 ≤ (E0 + E + 1) * (1 + N) := by rw [hD]; nlinarith
    have h3 : (D + 1) ^ d ≤ (E0 + E + 1) ^ d * (1 + N) ^ e :=
      calc (D + 1) ^ d ≤ ((E0 + E + 1) * (1 + N)) ^ d := Nat.pow_le_pow_left h2 d
        _ = (E0 + E + 1) ^ d * (1 + N) ^ d := by rw [mul_pow]
        _ ≤ (E0 + E + 1) ^ d * (1 + N) ^ e :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hde)
    calc l * (t * (D + 1) ^ d) ≤ l * (t * ((E0 + E + 1) ^ d * (1 + N) ^ e)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
      _ = l * (t * (E0 + E + 1) ^ d) * (1 + N) ^ e := by ring
  calc Module.rank K (OMA.S_mo_392026.filt (K := K) part m lam)
      ≤ Module.rank K (LinearMap.range Λ) := Submodule.rank_mono hfilt
    _ ≤ Module.rank K (Fin l → Fin t → V) := rank_range_le Λ
    _ = (l : Cardinal) * ((t : Cardinal) * Module.rank K V) := by
        rw [rank_fun_eq_lift_mul, rank_fun_eq_lift_mul]; simp
    _ ≤ (l : Cardinal) * ((t : Cardinal) * (((D + 1) ^ d : ℕ) : Cardinal)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hV)
    _ = ((l * (t * (D + 1) ^ d) : ℕ) : Cardinal) := by push_cast; rfl
    _ ≤ _ := by exact_mod_cast hnat

end OMA.X392026

theorem OMA.solution : type_of% @OMA.S_mo_392026.main :=
  OMA.X392026.growth_bound
