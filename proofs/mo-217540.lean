import OMAStatements.S_mo_217540

open OMA.S_mo_217540

private lemma isLocalization_step {R : Type} [CommRing R]
    (p q : PrimeSpectrum R) (hpq : p ≤ q)
    (A : CommAlgCat.{0} R)
    (e : A ≃ₐ[R] Localization.AtPrime q.asIdeal) :
    Nonempty (localizeStep A p ≃ₐ[R] Localization.AtPrime p.asIdeal) := by
  let S : Submonoid A := stepDenominators A p
  let B := Localization S
  letI : Algebra R B :=
    ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have halg : ∀ r : R, algebraMap R B r = algebraMap A B (algebraMap R A r) := fun _ => rfl
  have hS_char : ∀ b ∈ S, ∃ (r : R) (t : q.asIdeal.primeCompl),
      r ∉ p.asIdeal ∧ algebraMap R A t * b = algebraMap R A r := by
    intro b hb
    induction hb using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj q.asIdeal.primeCompl (e x)
      have hrt' : algebraMap R A t * x = algebraMap R A r := by
        apply e.injective
        rw [map_mul, AlgEquiv.commutes, AlgEquiv.commutes]
        simpa [mul_comm] using hrt
      refine ⟨r, t, ?_, hrt'⟩
      intro hrp
      apply hx
      have ht_unit : IsUnit (algebraMap R A t) := by
        have hu := (IsLocalization.map_units (Localization.AtPrime q.asIdeal) t).map e.symm.toRingHom
        simpa [AlgEquiv.commutes] using hu
      obtain ⟨u, hu⟩ := ht_unit
      have hx_eq : x = (↑u⁻¹ : A) * algebraMap R A r := by
        calc
          x = (↑u⁻¹ : A) * (↑u * x) := by rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (↑u⁻¹ : A) * (algebraMap R A t * x) := by rw [hu]
          _ = (↑u⁻¹ : A) * algebraMap R A r := by rw [hrt']
      rw [hx_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hrp)
    | one =>
      refine ⟨1, 1, p.isPrime.one_notMem, by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨r₁, t₁, hr₁, h₁⟩ := ihx
      obtain ⟨r₂, t₂, hr₂, h₂⟩ := ihy
      refine ⟨r₁ * r₂, t₁ * t₂, p.isPrime.mul_notMem hr₁ hr₂, ?_⟩
      calc
        algebraMap R A (t₁ * t₂) * (x * y)
            = (algebraMap R A t₁ * x) * (algebraMap R A t₂ * y) := by
              rw [map_mul]; ring
        _ = algebraMap R A r₁ * algebraMap R A r₂ := by rw [h₁, h₂]
        _ = algebraMap R A (r₁ * r₂) := by rw [map_mul]
  haveI : IsLocalization p.asIdeal.primeCompl B := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      have hs_mem : algebraMap R A s ∈ S := by
        apply Submonoid.subset_closure
        intro hmem
        have hmem' : algebraMap R (Localization.AtPrime q.asIdeal) s ∈
            p.asIdeal.map (algebraMap R (Localization.AtPrime q.asIdeal)) := by
          have := Ideal.mem_map_of_mem e.toRingHom hmem
          rw [Ideal.map_map] at this
          have hcomp : e.toRingHom.comp (algebraMap R A) =
              algebraMap R (Localization.AtPrime q.asIdeal) := by
            ext r
            exact e.commutes r
          rw [hcomp] at this
          simpa [AlgEquiv.commutes] using this
        rw [IsLocalization.mem_map_algebraMap_iff q.asIdeal.primeCompl] at hmem'
        obtain ⟨⟨r, t⟩, hrt⟩ := hmem'
        have heq : algebraMap R (Localization.AtPrime q.asIdeal) (t * s) =
            algebraMap R (Localization.AtPrime q.asIdeal) r := by
          rw [map_mul]
          simpa [mul_comm] using hrt
        obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists q.asIdeal.primeCompl _).mp heq
        have hus : (u : R) * ((t : R) * (s : R)) ∈ p.asIdeal := by
          rw [hu]
          exact p.asIdeal.mul_mem_left u r.2
        have hu_not : (u : R) ∉ p.asIdeal := fun h => u.2 (hpq h)
        have ht_not : (t : R) ∉ p.asIdeal := fun h => t.2 (hpq h)
        have hts_not : (t : R) * (s : R) ∉ p.asIdeal := p.isPrime.mul_notMem ht_not s.2
        exact p.isPrime.mul_notMem hu_not hts_not hus
      exact IsLocalization.map_units B ⟨algebraMap R A s, hs_mem⟩
    · intro z
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj S z
      obtain ⟨⟨r₁, t₁⟩, h₁⟩ := IsLocalization.surj q.asIdeal.primeCompl (e a)
      have h₁' : algebraMap R A t₁ * a = algebraMap R A r₁ := by
        apply e.injective
        rw [map_mul, AlgEquiv.commutes, AlgEquiv.commutes]
        simpa [mul_comm] using h₁
      obtain ⟨r₂, t₂, hr₂, h₂⟩ := hS_char b.1 b.2
      have ht₁_not : (t₁ : R) ∉ p.asIdeal := fun h => t₁.2 (hpq h)
      refine ⟨(r₁ * t₂, ⟨t₁ * r₂, p.isPrime.mul_notMem ht₁_not hr₂⟩), ?_⟩
      dsimp only
      rw [halg, halg, map_mul, map_mul, map_mul, map_mul]
      have h₂B : algebraMap A B (algebraMap R A t₂) * algebraMap A B b.1 =
          algebraMap A B (algebraMap R A r₂) := by
        rw [← map_mul, h₂]
      have h₁B : algebraMap A B (algebraMap R A t₁) * algebraMap A B a =
          algebraMap A B (algebraMap R A r₁) := by
        rw [← map_mul, h₁']
      calc
        z * (algebraMap A B (algebraMap R A t₁) * algebraMap A B (algebraMap R A r₂))
            = z * (algebraMap A B (algebraMap R A t₁) *
                (algebraMap A B (algebraMap R A t₂) * algebraMap A B b.1)) := by rw [h₂B]
        _ = (z * algebraMap A B b.1) *
              (algebraMap A B (algebraMap R A t₁) * algebraMap A B (algebraMap R A t₂)) := by ring
        _ = algebraMap A B a *
              (algebraMap A B (algebraMap R A t₁) * algebraMap A B (algebraMap R A t₂)) := by rw [hab]
        _ = (algebraMap A B (algebraMap R A t₁) * algebraMap A B a) *
              algebraMap A B (algebraMap R A t₂) := by ring
        _ = algebraMap A B (algebraMap R A r₁) * algebraMap A B (algebraMap R A t₂) := by rw [h₁B]
    · intro r₁ r₂ h
      rw [halg, halg] at h
      obtain ⟨b, hb⟩ := (IsLocalization.eq_iff_exists S B).mp h
      obtain ⟨s, t, hs, hst⟩ := hS_char b.1 b.2
      have hA : algebraMap R A (s * r₁) = algebraMap R A (s * r₂) := by
        calc
          algebraMap R A (s * r₁) = algebraMap R A s * algebraMap R A r₁ := map_mul _ _ _
          _ = (algebraMap R A t * b.1) * algebraMap R A r₁ := by rw [hst]
          _ = algebraMap R A t * (b.1 * algebraMap R A r₁) := by ring
          _ = algebraMap R A t * (b.1 * algebraMap R A r₂) := by rw [hb]
          _ = (algebraMap R A t * b.1) * algebraMap R A r₂ := by ring
          _ = algebraMap R A s * algebraMap R A r₂ := by rw [hst]
          _ = algebraMap R A (s * r₂) := (map_mul _ _ _).symm
      have hq : algebraMap R (Localization.AtPrime q.asIdeal) (s * r₁) =
          algebraMap R (Localization.AtPrime q.asIdeal) (s * r₂) := by
        simpa [AlgEquiv.commutes] using congr_arg e hA
      obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists q.asIdeal.primeCompl _).mp hq
      have hu_not : (u : R) ∉ p.asIdeal := fun h => u.2 (hpq h)
      refine ⟨⟨u * s, p.isPrime.mul_notMem hu_not hs⟩, ?_⟩
      simpa [mul_assoc] using hu
  exact ⟨IsLocalization.algEquiv p.asIdeal.primeCompl B (Localization.AtPrime p.asIdeal)⟩

theorem OMA.solution : type_of% @OMA.S_mo_217540.main := by
  intro R _ p qs hchain
  induction qs generalizing p with
  | nil =>
    exact ⟨AlgEquiv.refl⟩
  | cons q qs ih =>
    have hpq : p ≤ q := (List.pairwise_cons.mp hchain).1 q List.mem_cons_self
    have hqchain : (q :: qs).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hchain).2
    obtain ⟨e⟩ := ih q hqchain
    exact isLocalization_step p q hpq (iteratedLocalization q qs) e
