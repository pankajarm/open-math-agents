import OMAStatements.S_mo_457572

namespace OMA.S_mo_457572

private lemma part1 {R : Type*} [CommRing R] {p N D : ℕ}
    (F : HidaEigenform R p N) (η : ℕ → ℤ)
    (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0)
    (hcm : HasCMBy F η D)
    (ℓ : ℕ) (hℓ : Nat.Prime ℓ) (hD : ¬ ℓ ∣ D) (hη : η ℓ = -1) :
    F.coeff ℓ = 0 := by
  have h1 := hcm ℓ hℓ hD
  rw [hη] at h1
  apply h2
  have hsub : (2 : R) * F.coeff ℓ = F.coeff ℓ - ((-1 : ℤ) : R) * F.coeff ℓ := by
    push_cast; ring
  rw [hsub, h1, sub_self]

private lemma legendreSym_nat_pow (q : ℕ) [Fact (Nat.Prime q)] (a k : ℕ) :
    legendreSym q ((a ^ k : ℕ) : ℤ) = (legendreSym q (a : ℤ)) ^ k := by
  induction k with
  | zero => simp [legendreSym.at_one]
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, legendreSym.mul, ih, pow_succ]

private lemma legendreSym_sq_eq_one {q ℓ : ℕ} [Fact (Nat.Prime q)] (h : ¬ q ∣ ℓ) :
    (legendreSym q (ℓ : ℤ)) ^ 2 = 1 := by
  have hne : ((ℓ : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact h (Int.ofNat_dvd.mp h0)
  rcases legendreSym.eq_one_or_neg_one q hne with h1 | h1 <;> rw [h1] <;> norm_num

private lemma part2 {R : Type*} [CommRing R] {p N q : ℕ}
    (F : HidaEigenform R p N)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (_hq2 : q ≠ 2) (hqp : q ≠ p) :
    ∃ G : HidaEigenform R p (N * q),
      (∀ n : ℕ, q ∣ n → G.coeff n = 0) ∧
      (HasCM G ↔ HasCM F) := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  let G : HidaEigenform R p (N * q) := {
    coeff := fun n => (legendreSym q (n : ℤ) : R) * F.coeff n
    nebentypus := F.nebentypus
    coeff_one := by
      simp [legendreSym.at_one, F.coeff_one]
    coeff_mul_coprime := by
      intro m n hmn
      rw [Nat.cast_mul, legendreSym.mul, Int.cast_mul, F.coeff_mul_coprime hmn]
      ring
    hecke_prime_pow := by
      intro ℓ hℓ hndvd r
      have hndvd_Np : ¬ ℓ ∣ N * p := fun h => hndvd (by
        rcases h with ⟨k, hk⟩
        refine ⟨k * q, ?_⟩
        calc N * q * p = N * p * q := by ring
          _ = ℓ * k * q := by rw [hk]
          _ = ℓ * (k * q) := by ring)
      have hnq : ¬ q ∣ ℓ := fun h => by
        have hqeq : q = ℓ := (hℓ.dvd_iff_eq hq.ne_one).mp h |>.symm
        subst hqeq
        exact hndvd ⟨N * p, by ring⟩
      have hsqZ : (legendreSym q (ℓ : ℤ)) ^ 2 = 1 := legendreSym_sq_eq_one hnq
      have hsq : ((legendreSym q (ℓ : ℤ) : R)) ^ 2 = 1 := by
        rw [← Int.cast_pow, hsqZ, Int.cast_one]
      have hpow : ∀ k : ℕ, (legendreSym q ((ℓ ^ k : ℕ) : ℤ) : R) =
          (legendreSym q (ℓ : ℤ) : R) ^ k := fun k => by
        rw [legendreSym_nat_pow]; push_cast; rfl
      rw [hpow (r + 2), hpow (r + 1), hpow r, F.hecke_prime_pow hℓ hndvd_Np r]
      have hcalc : (legendreSym q (ℓ : ℤ) : R) ^ (r + 2) *
            (F.coeff ℓ * F.coeff (ℓ ^ (r + 1)) - F.nebentypus ℓ * F.coeff (ℓ ^ r)) =
          (legendreSym q (ℓ : ℤ) : R) * F.coeff ℓ *
            ((legendreSym q (ℓ : ℤ) : R) ^ (r + 1) * F.coeff (ℓ ^ (r + 1))) -
          F.nebentypus ℓ * ((legendreSym q (ℓ : ℤ) : R) ^ 2 *
            ((legendreSym q (ℓ : ℤ) : R) ^ r * F.coeff (ℓ ^ r))) := by
        ring
      rw [hcalc, hsq, one_mul]
    p_ordinary := by
      have hnqp : ¬ q ∣ p := fun h =>
        hqp ((hp.dvd_iff_eq hq.ne_one).mp h |>.symm)
      have hne : ((p : ℤ) : ZMod q) ≠ 0 := by
        intro h0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
        exact hnqp (Int.ofNat_dvd.mp h0)
      have hu : IsUnit (legendreSym q (p : ℤ) : R) := by
        rcases legendreSym.eq_one_or_neg_one q hne with h1 | h1
        · rw [h1]; simp
        · rw [h1]; simp
      exact hu.mul F.p_ordinary
  }
  refine ⟨G, ?_, ?_⟩
  · intro n hqn
    change (legendreSym q (n : ℤ) : R) * F.coeff n = 0
    have h0 : legendreSym q (n : ℤ) = 0 := by
      rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.ofNat_dvd.mpr hqn
    rw [h0, Int.cast_zero, zero_mul]
  · constructor
    · rintro ⟨D, η, hη, hcm⟩
      let η' : ℕ → ℤ := fun n => if Nat.Coprime n q then η n else 0
      refine ⟨D * q, η', ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [η', hη.1]
        · intro m n
          dsimp only [η']
          by_cases hm : Nat.Coprime m q <;> by_cases hn : Nat.Coprime n q
          · rw [if_pos (hm.mul_left hn), if_pos hm, if_pos hn, hη.2.1]
          · rw [if_neg (fun h => hn (Nat.coprime_mul_iff_left.mp h).2), if_neg hn, mul_zero]
          · rw [if_neg (fun h => hm (Nat.coprime_mul_iff_left.mp h).1), if_neg hm, zero_mul]
          · rw [if_neg (fun h => hm (Nat.coprime_mul_iff_left.mp h).1), if_neg hm, zero_mul]
        · intro n hnc
          dsimp only [η']
          by_cases hnq : Nat.Coprime n q
          · rw [if_pos hnq]
            apply hη.2.2.1
            intro hnd
            exact hnc (hnd.mul_right hnq)
          · rw [if_neg hnq]
        · intro n hc
          dsimp only [η']
          have hnq : Nat.Coprime n q := hc.coprime_mul_left_right
          have hnd : Nat.Coprime n D := hc.coprime_mul_right_right
          rw [if_pos hnq]
          exact hη.2.2.2.1 n hnd
        · intro M
          rcases hη.2.2.2.2 (max M q) with ⟨ℓ, hℓgt, hℓp, hℓD, hℓval⟩
          have hℓM : M < ℓ := lt_of_le_of_lt (le_max_left M q) hℓgt
          have hℓq : q < ℓ := lt_of_le_of_lt (le_max_right M q) hℓgt
          have hndvd_q : ¬ ℓ ∣ q := Nat.not_dvd_of_pos_of_lt hq.pos hℓq
          have hcop : Nat.Coprime ℓ q := hℓp.coprime_iff_not_dvd.mpr hndvd_q
          refine ⟨ℓ, hℓM, hℓp, ?_, ?_⟩
          · intro hdvd
            rcases hℓp.dvd_mul.mp hdvd with h | h
            · exact hℓD h
            · exact hndvd_q h
          · dsimp only [η']
            rw [if_pos hcop, hℓval]
      · intro ℓ hℓ hndvd
        have hndvd_D : ¬ ℓ ∣ D := fun h => hndvd (dvd_mul_of_dvd_left h q)
        have hndvd_q : ¬ ℓ ∣ q := fun h => hndvd (dvd_mul_of_dvd_right h D)
        have hcop : Nat.Coprime ℓ q := hℓ.coprime_iff_not_dvd.mpr hndvd_q
        have hnqℓ : ¬ q ∣ ℓ := fun h =>
          hndvd_q (by
            have hqeq : q = ℓ := (hℓ.dvd_iff_eq hq.ne_one).mp h |>.symm
            rw [hqeq])
        have hsq : ((legendreSym q (ℓ : ℤ) : R)) ^ 2 = 1 := by
          rw [← Int.cast_pow, legendreSym_sq_eq_one hnqℓ, Int.cast_one]
        have hG := hcm ℓ hℓ hndvd_D
        change (η ℓ : R) * ((legendreSym q (ℓ : ℤ) : R) * F.coeff ℓ) =
          (legendreSym q (ℓ : ℤ) : R) * F.coeff ℓ at hG
        have hη' : η' ℓ = η ℓ := if_pos hcop
        rw [hη']
        have hmul := congr_arg (fun x => (legendreSym q (ℓ : ℤ) : R) * x) hG
        have hlhs : (legendreSym q (ℓ : ℤ) : R) *
              ((η ℓ : R) * ((legendreSym q (ℓ : ℤ) : R) * F.coeff ℓ)) =
            ((legendreSym q (ℓ : ℤ) : R) ^ 2) * ((η ℓ : R) * F.coeff ℓ) := by ring
        have hrhs : (legendreSym q (ℓ : ℤ) : R) *
              ((legendreSym q (ℓ : ℤ) : R) * F.coeff ℓ) =
            ((legendreSym q (ℓ : ℤ) : R) ^ 2) * F.coeff ℓ := by ring
        rw [hlhs, hrhs, hsq, one_mul, one_mul] at hmul
        exact hmul
    · rintro ⟨D, η, hη, hcm⟩
      refine ⟨D, η, hη, ?_⟩
      intro ℓ hℓ hD
      change (η ℓ : R) * ((legendreSym q (ℓ : ℤ) : R) * F.coeff ℓ) =
        (legendreSym q (ℓ : ℤ) : R) * F.coeff ℓ
      calc
        (η ℓ : R) * ((legendreSym q (ℓ : ℤ) : R) * F.coeff ℓ)
            = (legendreSym q (ℓ : ℤ) : R) * ((η ℓ : R) * F.coeff ℓ) := by ring
        _ = (legendreSym q (ℓ : ℤ) : R) * F.coeff ℓ := by rw [hcm ℓ hℓ hD]

private lemma part3 (p : ℕ) (hp : Nat.Prime p) :
    ∃ (N : ℕ) (G : HidaEigenform ℤ p N),
      (∃ n : ℕ, 1 ≤ n ∧ G.coeff n = 0) ∧ ¬ HasCM G := by
  let F : HidaEigenform ℤ p 1 := {
    coeff := fun _ => 1
    nebentypus := fun _ => 0
    coeff_one := rfl
    coeff_mul_coprime := fun _ => by norm_num
    hecke_prime_pow := fun _ _ _ _ => by norm_num
    p_ordinary := isUnit_one
  }
  have hF_no_cm : ¬ HasCM F := by
    rintro ⟨D, η, hη, hcm⟩
    rcases hη.2.2.2.2 0 with ⟨ℓ, _, hℓp, hℓD, hℓval⟩
    have h1 := hcm ℓ hℓp hℓD
    change (η ℓ : ℤ) * 1 = 1 at h1
    rw [hℓval] at h1
    omega
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (max p 2 + 1)
  have hq2 : q ≠ 2 := by
    have : 2 < q := lt_of_le_of_lt (le_max_right p 2) (Nat.lt_of_succ_le hqge)
    omega
  have hqp : q ≠ p := by
    have : p < q := lt_of_le_of_lt (le_max_left p 2) (Nat.lt_of_succ_le hqge)
    omega
  rcases part2 F hp hq hq2 hqp with ⟨G, hGq, hGcm⟩
  refine ⟨1 * q, G, ⟨q, hq.one_lt.le, hGq q (dvd_refl q)⟩, ?_⟩
  exact fun h => hF_no_cm (hGcm.mp h)

end OMA.S_mo_457572

theorem OMA.solution : type_of% @OMA.S_mo_457572.main :=
  ⟨fun F η h2 hcm ℓ hℓ hD hη => OMA.S_mo_457572.part1 F η h2 hcm ℓ hℓ hD hη,
   fun F hp hq hq2 hqp => OMA.S_mo_457572.part2 F hp hq hq2 hqp,
   fun p hp => OMA.S_mo_457572.part3 p hp⟩
