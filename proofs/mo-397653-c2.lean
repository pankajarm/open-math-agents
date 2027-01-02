import OMAStatements.S_mo_397653_c2

/-!
# Proof of `mo-397653-c2`: Fontaine's theta and B_dR^+ residue map splitting

Source: https://mathoverflow.net/questions/397653
Credit: @pankajarm, @Volkopat, @bigdegenenergy

Prior edition credits:
- Parent statement `statements/mo-397653.lean` (PR #232813): @Volkopat.
- Parent proof `proofs/mo-397653.lean` (PR #233848): @bigdegenenergy (adapted
  below in `MO397653Parent` for Conjuncts 1 and 2).
- This completing edition `mo-397653-c2` (algebraic splitting of `thetaBDeRhamPlus`
  via Hensel lifting in `AdicCompletion` plus Zorn's lemma, and topological
  non-splitting for the `ker θ`-adic topology): @pankajarm.
-/

open OMA.S_mo_397653_c2

namespace MO397653Parent

theorem no_power (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [IsDomain R] [CharP R p] [PerfectRing R p]
    (n : ℕ) (a : WittVector p R) :
    a ^ p ≠ (p : WittVector p R) ^ (n * p + 1) := by
  let c : WittVector p R →+* R := WittVector.constantCoeff
  have hc : c (p : WittVector p R) = 0 := WittVector.coeff_p_zero p R
  have hnz : (p : WittVector p R) ≠ 0 := WittVector.p_nonzero p R
  have hunit : ¬ IsUnit (p : WittVector p R) := by
    intro hu
    have hv := hu.map c
    rw [hc] at hv
    exact not_isUnit_zero hv
  have hp : p.Prime := Fact.out
  induction n generalizing a with
  | zero =>
    intro h
    have h0 : (c a) ^ p = 0 := by
      rw [← map_pow, h, map_pow, hc, zero_pow (by omega : 0 * p + 1 ≠ 0)]
    have ha : (p : WittVector p R) ∣ a :=
      Ideal.mem_span_singleton.mp
        ((WittVector.mem_span_p_iff_coeff_zero_eq_zero a).mpr (eq_zero_of_pow_eq_zero h0))
    obtain ⟨b, rfl⟩ := ha
    rw [mul_pow] at h
    have hd : (p : WittVector p R) ^ p ∣ (p : WittVector p R) ^ (0 * p + 1) :=
      ⟨b ^ p, h.symm⟩
    have := (pow_dvd_pow_iff hnz hunit).mp hd
    have := hp.two_le
    omega
  | succ n ih =>
    intro h
    have h0 : (c a) ^ p = 0 := by
      rw [← map_pow, h, map_pow, hc, zero_pow (by omega : (n + 1) * p + 1 ≠ 0)]
    have ha : (p : WittVector p R) ∣ a :=
      Ideal.mem_span_singleton.mp
        ((WittVector.mem_span_p_iff_coeff_zero_eq_zero a).mpr (eq_zero_of_pow_eq_zero h0))
    obtain ⟨b, rfl⟩ := ha
    rw [mul_pow, Nat.succ_mul, show n * p + p + 1 = p + (n * p + 1) by omega,
      pow_add] at h
    exact ih b (mul_left_cancel₀ (pow_ne_zero _ hnz) h)

lemma parent_non_splitting (p : ℕ) [Fact p.Prime] :
    (¬ Nonempty (𝓞_ℂ_[p] →+* WittVector p (PreTilt 𝓞_ℂ_[p] p))) ∧
    (¬ Nonempty (ℂ_[p] →+* Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)))) := by
  have hp' : p.Prime := Fact.out
  let R := PreTilt 𝓞_ℂ_[p] p
  have : IsDomain R :=
    PreTilt.isDomain ℂ_[p] (PadicComplex.valued p).v 𝓞_ℂ_[p] (PadicComplexInt.integers p) p
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hp'.pos
  constructor
  · rintro ⟨f⟩
    have hv : (PadicComplex.valued p).v x ≤ 1 := by
      apply (pow_le_one_iff hp'.ne_zero).mp
      rw [← map_pow, hx]
      have h := (PadicComplexInt.integers p).2 (p : 𝓞_ℂ_[p])
      rwa [map_natCast] at h
    let y : 𝓞_ℂ_[p] := ⟨x, hv⟩
    have hy : y ^ p = (p : 𝓞_ℂ_[p]) := by
      apply Subtype.ext
      exact hx
    have hf : f y ^ p = (p : WittVector p R) := by
      rw [← map_pow, hy, map_natCast]
    exact no_power p R 0 (f y) (by simpa using hf)
  · rintro ⟨f⟩
    let W := WittVector p R
    let q : W := p
    let S := Localization.Away q
    let F : W →+* S := algebraMap W S
    have hq : q ≠ 0 := WittVector.p_nonzero p R
    have hf : f x ^ p = F q := by
      rw [← map_pow, hx, map_natCast]
      exact (map_natCast F p).symm
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj q (f x)
    change f x * F q ^ n = F a at ha
    have h : F (a ^ p) = F (q ^ (n * p + 1)) := by
      rw [map_pow, ← ha, mul_pow, hf, ← pow_mul, map_pow]
      rw [pow_succ, mul_comm]
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq q h
    exact no_power p R n a (mul_left_cancel₀ (pow_ne_zero m hq) hm)

end MO397653Parent

namespace MO397653BDeRham

section GeneralAdicSection

variable {A : Type*} [CommRing A] {I : Ideal A}
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
lemma isUnit_mk_pow_of_mk_ne_zero (eI : A ⧸ I ≃+* K) {a : A}
    (ha : Ideal.Quotient.mk I a ≠ 0) (n : ℕ) :
    IsUnit (Ideal.Quotient.mk (I ^ n) a) := by
  have hea : eI (Ideal.Quotient.mk I a) ≠ 0 := fun h => ha (eI.injective (by simpa using h))
  have hunit1 : IsUnit (Ideal.Quotient.mk I a) := by
    obtain ⟨u, hu⟩ := (isUnit_iff_ne_zero.mpr hea)
    refine ⟨⟨eI.symm u.1, eI.symm u.2, ?_, ?_⟩, ?_⟩
    · rw [← map_mul, u.3, map_one]
    · rw [← map_mul, u.4, map_one]
    · apply eI.injective
      simpa using hu
  obtain ⟨u, hu⟩ := hunit1
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (A ⧸ I)ˣ).1
  have hab1 : Ideal.Quotient.mk I (a * b) = 1 := by
    rw [map_mul, hb, ← hu]
    exact u.mul_inv
  have hyI : 1 - a * b ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hab1, sub_self]
  set y : A := 1 - a * b
  have hy_pow : y ^ n ∈ I ^ n := Ideal.pow_mem_pow hyI n
  set z : A ⧸ I ^ n := Ideal.Quotient.mk (I ^ n) y
  have hzn : z ^ n = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hy_pow
  have hgeom : (1 - z) * ∑ k ∈ Finset.range n, z ^ k = 1 := by
    rw [mul_comm, geom_sum_mul_neg, hzn, sub_zero]
  have hab_eq : Ideal.Quotient.mk (I ^ n) a * Ideal.Quotient.mk (I ^ n) b = 1 - z := by
    dsimp only [z, y]
    rw [← map_mul, map_sub, map_one, sub_sub_cancel]
  have hmul_eq : Ideal.Quotient.mk (I ^ n) a *
      (Ideal.Quotient.mk (I ^ n) b * ∑ k ∈ Finset.range n, z ^ k) = 1 := by
    rw [← mul_assoc, hab_eq, hgeom]
  exact ⟨⟨Ideal.Quotient.mk (I ^ n) a,
    Ideal.Quotient.mk (I ^ n) b * ∑ k ∈ Finset.range n, z ^ k,
    hmul_eq, by rw [mul_comm]; exact hmul_eq⟩, rfl⟩

lemma factor_evalₐ_eq {m n : ℕ} (hmn : m ≤ n) (x : AdicCompletion I A) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  have hx : x.val n = Submodule.Quotient.mk a := by
    have h1 := AdicCompletion.factor_evalₐ_eq_eval I x (show I ^ n ≤ I ^ n • ⊤ by simp)
    rw [← ha, Ideal.Quotient.factor_mk] at h1
    exact h1.symm
  have hm : x.val m = Submodule.Quotient.mk a := by
    have h2 := x.property hmn
    rw [hx] at h2
    exact h2.symm
  have h3 := AdicCompletion.factor_eval_eq_evalₐ I x (show I ^ m • ⊤ ≤ I ^ m by simp)
  change Submodule.factor (show I ^ m • ⊤ ≤ I ^ m by simp) (x.val m) =
    AdicCompletion.evalₐ I m x at h3
  rw [hm] at h3
  rw [← ha, Ideal.Quotient.factor_mk, ← h3]
  rfl

omit [CharZero K] in
lemma isUnit_of_pi_ne_zero (eI : A ⧸ I ≃+* K) {x : AdicCompletion I A}
    (hx : eI (AdicCompletion.evalOneₐ I x) ≠ 0) : IsUnit x := by
  have hx1 : AdicCompletion.evalOneₐ I x ≠ 0 := fun h => hx (by simp [h])
  have hunit_n : ∀ n : ℕ, ∃ b : A,
      Ideal.Quotient.mk (I ^ n) b * AdicCompletion.evalₐ I n x = 1 := by
    intro n
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      have htop : (I ^ 0 : Ideal A) = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
      have : Subsingleton (A ⧸ I ^ 0) := by
        rw [htop]
        infer_instance
      exact Subsingleton.elim _ _
    | succ k =>
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (k + 1) x)
      have ha_ne : Ideal.Quotient.mk I a ≠ 0 := by
        have h1 : Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le k)))
            (AdicCompletion.evalₐ I (k + 1) x) = AdicCompletion.evalₐ I 1 x :=
          factor_evalₐ_eq (Nat.succ_le_succ (Nat.zero_le k)) x
        have h2 : Ideal.Quotient.factor (show I ^ 1 ≤ I by simp) (AdicCompletion.evalₐ I 1 x) =
            AdicCompletion.evalOneₐ I x := rfl
        rw [← ha, Ideal.Quotient.factor_mk] at h1
        rw [← h1, Ideal.Quotient.factor_mk] at h2
        rwa [h2]
      obtain ⟨u, hu⟩ := isUnit_mk_pow_of_mk_ne_zero eI ha_ne (k + 1)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (A ⧸ I ^ (k + 1))ˣ).1
      refine ⟨b, ?_⟩
      rw [← ha, hb, ← hu]
      exact u.inv_mul
  choose b hb using hunit_n
  have hcauchy : AdicCompletion.IsAdicCauchy I A b := by
    intro m n hmn
    have hsmul : (I ^ m • (⊤ : Submodule A A) : Ideal A) = I ^ m := by simp
    rw [SModEq.sub_mem, hsmul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have hfn : Ideal.Quotient.mk (I ^ m) (b n) * AdicCompletion.evalₐ I m x = 1 := by
      have h := congrArg (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)) (hb n)
      rw [map_mul, map_one, Ideal.Quotient.factor_mk, factor_evalₐ_eq hmn x] at h
      exact h
    calc Ideal.Quotient.mk (I ^ m) (b m)
        = Ideal.Quotient.mk (I ^ m) (b m) * 1 := (mul_one _).symm
      _ = Ideal.Quotient.mk (I ^ m) (b m) *
          (AdicCompletion.evalₐ I m x * Ideal.Quotient.mk (I ^ m) (b n)) := by
            rw [mul_comm (AdicCompletion.evalₐ I m x), hfn]
      _ = (Ideal.Quotient.mk (I ^ m) (b m) * AdicCompletion.evalₐ I m x) *
          Ideal.Quotient.mk (I ^ m) (b n) := (mul_assoc _ _ _).symm
      _ = Ideal.Quotient.mk (I ^ m) (b n) := by rw [hb m, one_mul]
  let y_seq : AdicCompletion.AdicCauchySequence I A := ⟨b, hcauchy⟩
  let y : AdicCompletion I A := AdicCompletion.mkₐ I y_seq
  have hxy : x * y = 1 := by
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_mul, map_one]
    dsimp only [y]
    rw [AdicCompletion.evalₐ_mkₐ, mul_comm]
    exact hb n
  exact ⟨⟨x, y, hxy, mul_comm x y ▸ hxy⟩, rfl⟩

lemma poly_eval_add_of_sq_eq_zero {R : Type*} [CommRing R] (f : Polynomial R) (a h : R)
    (hh : h ^ 2 = 0) :
    f.eval (a + h) = f.eval a + f.derivative.eval a * h := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add, Polynomial.derivative_add, ihp, ihq]
    ring
  | monomial n c =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    have hpow : ∀ k : ℕ, (a + h) ^ k = a ^ k + (k : R) * a ^ (k - 1) * h := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ m =>
          rw [pow_succ, ih]
          have h1 : ((m + 1 : ℕ) : R) * a ^ m * h * h = 0 := by
            have : h * h = 0 := by simpa [sq] using hh
            calc ((m + 1 : ℕ) : R) * a ^ m * h * h
                = ((m + 1 : ℕ) : R) * a ^ m * (h * h) := by ring
              _ = 0 := by rw [this, mul_zero]
          have h2 : a ^ (m + 1) * a = a ^ (m + 2) := (pow_succ a (m + 1)).symm
          have h3 : a ^ m * a = a ^ (m + 1) := (pow_succ a m).symm
          push_cast
          calc (a ^ (m + 1) + ((m : R) + 1) * a ^ m * h) * (a + h)
              = a ^ (m + 1) * a + (((m : R) + 1) * (a ^ m * a) + a ^ (m + 1)) * h +
                (((m : R) + 1) * a ^ m * h * h) := by ring
            _ = a ^ (m + 2) + ((m : R) + 1 + 1) * a ^ (m + 1) * h := by
                rw [h2, h3, show ((m : R) + 1) * a ^ m * h * h = 0 from by push_cast at h1; exact h1]
                ring
    rw [hpow n]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

omit [CharZero K] in
lemma hensel_lift (eI : A ⧸ I ≃+* K) (P : Polynomial (AdicCompletion I A)) (α : K)
    (hroot : (P.map (eI.toRingHom.comp (AdicCompletion.evalOneₐ I).toRingHom)).eval α = 0)
    (hderiv : (P.map (eI.toRingHom.comp (AdicCompletion.evalOneₐ I).toRingHom)).derivative.eval α ≠ 0) :
    ∃ r : AdicCompletion I A,
      P.eval r = 0 ∧ eI (AdicCompletion.evalOneₐ I r) = α := by
  let π : AdicCompletion I A →+* K := eI.toRingHom.comp (AdicCompletion.evalOneₐ I).toRingHom
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (eI.symm α)
  have heIa₀ : eI (Ideal.Quotient.mk I a₀) = α := by
    rw [ha₀, eI.apply_symm_apply]
  have hfactor_eval : ∀ (m n : ℕ) (hmn : m ≤ n) (x : A),
      (P.map (AdicCompletion.evalₐ I m).toRingHom).eval (Ideal.Quotient.mk (I ^ m) x) =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)
        ((P.map (AdicCompletion.evalₐ I n).toRingHom).eval (Ideal.Quotient.mk (I ^ n) x)) := by
    intro m n hmn x
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, Ideal.Quotient.factor_mk]
    congr 1
    ext c
    exact (factor_evalₐ_eq hmn c).symm
  have hfactor_one : ∀ (n : ℕ) (hn : 1 ≤ n) (x : A),
      (P.map π).eval (eI (Ideal.Quotient.mk I x)) =
      eI (Ideal.Quotient.factor (Ideal.pow_le_self (by omega : n ≠ 0))
        ((P.map (AdicCompletion.evalₐ I n).toRingHom).eval (Ideal.Quotient.mk (I ^ n) x))) := by
    intro n hn x
    have hcomp : eI.toRingHom.comp
        ((Ideal.Quotient.factor (Ideal.pow_le_self (by omega : n ≠ 0))).comp
          (AdicCompletion.evalₐ I n).toRingHom) = π := by
      ext c
      change eI (Ideal.Quotient.factor (Ideal.pow_le_self (by omega : n ≠ 0))
        (AdicCompletion.evalₐ I n c)) = eI (AdicCompletion.evalOneₐ I c)
      congr 1
      have h1 := factor_evalₐ_eq hn c
      have h2 : Ideal.Quotient.factor (show I ^ 1 ≤ I by simp) (AdicCompletion.evalₐ I 1 c) =
          AdicCompletion.evalOneₐ I c := rfl
      rw [← h2, ← h1]
      exact (Ideal.Quotient.factor_comp_apply (Ideal.pow_le_pow_right hn)
        (show I ^ 1 ≤ I by simp) (AdicCompletion.evalₐ I n c)).symm
    rw [Polynomial.eval_map, Polynomial.eval_map, ← hcomp]
    simp only [Polynomial.hom_eval₂, Ideal.Quotient.factor_mk]
    exact (Polynomial.hom_eval₂ P _ eI.toRingHom _).symm
  have hfactor_deriv_one : ∀ (n : ℕ) (hn : 1 ≤ n) (x : A),
      (P.map π).derivative.eval (eI (Ideal.Quotient.mk I x)) =
      eI (Ideal.Quotient.factor (Ideal.pow_le_self (by omega : n ≠ 0))
        ((P.map (AdicCompletion.evalₐ I n).toRingHom).derivative.eval
          (Ideal.Quotient.mk (I ^ n) x))) := by
    intro n hn x
    have hcomp : eI.toRingHom.comp
        ((Ideal.Quotient.factor (Ideal.pow_le_self (by omega : n ≠ 0))).comp
          (AdicCompletion.evalₐ I n).toRingHom) = π := by
      ext c
      change eI (Ideal.Quotient.factor (Ideal.pow_le_self (by omega : n ≠ 0))
        (AdicCompletion.evalₐ I n c)) = eI (AdicCompletion.evalOneₐ I c)
      congr 1
      have h1 := factor_evalₐ_eq hn c
      have h2 : Ideal.Quotient.factor (show I ^ 1 ≤ I by simp) (AdicCompletion.evalₐ I 1 c) =
          AdicCompletion.evalOneₐ I c := rfl
      rw [← h2, ← h1]
      exact (Ideal.Quotient.factor_comp_apply (Ideal.pow_le_pow_right hn)
        (show I ^ 1 ≤ I by simp) (AdicCompletion.evalₐ I n c)).symm
    rw [Polynomial.derivative_map, Polynomial.derivative_map,
      Polynomial.eval_map, Polynomial.eval_map, ← hcomp]
    simp only [Polynomial.hom_eval₂, Ideal.Quotient.factor_mk]
    exact (Polynomial.hom_eval₂ P.derivative _ eI.toRingHom _).symm
  have hstep : ∀ (n : ℕ), 1 ≤ n → ∀ a : A,
      (P.map (AdicCompletion.evalₐ I n).toRingHom).eval (Ideal.Quotient.mk (I ^ n) a) = 0 →
      Ideal.Quotient.mk I a = Ideal.Quotient.mk I a₀ →
      ∃ a' : A,
        (P.map (AdicCompletion.evalₐ I (n + 1)).toRingHom).eval (Ideal.Quotient.mk (I ^ (n + 1)) a') = 0 ∧
        Ideal.Quotient.mk (I ^ n) a' = Ideal.Quotient.mk (I ^ n) a ∧
        Ideal.Quotient.mk I a' = Ideal.Quotient.mk I a₀ := by
    intro n hn a hpa ha_mod
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective
      ((P.map (AdicCompletion.evalₐ I (n + 1)).toRingHom).eval (Ideal.Quotient.mk (I ^ (n + 1)) a))
    have hv_mem : v ∈ I ^ n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h := hfactor_eval n (n + 1) (Nat.le_succ n) a
      rw [hpa, ← hv, Ideal.Quotient.factor_mk] at h
      exact h.symm
    obtain ⟨u_raw, hu_raw⟩ := Ideal.Quotient.mk_surjective
      ((P.map (AdicCompletion.evalₐ I (n + 1)).toRingHom).derivative.eval
        (Ideal.Quotient.mk (I ^ (n + 1)) a))
    have hu_ne : Ideal.Quotient.mk I u_raw ≠ 0 := by
      have h := hfactor_deriv_one (n + 1) (Nat.le_succ_of_le hn) a
      rw [ha_mod, heIa₀, ← hu_raw, Ideal.Quotient.factor_mk] at h
      intro hzero
      rw [hzero, map_zero] at h
      exact hderiv h
    obtain ⟨u, hu⟩ := isUnit_mk_pow_of_mk_ne_zero eI hu_ne (n + 1)
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (A ⧸ I ^ (n + 1))ˣ).1
    have hdu : Ideal.Quotient.mk (I ^ (n + 1)) d *
        (P.map (AdicCompletion.evalₐ I (n + 1)).toRingHom).derivative.eval
          (Ideal.Quotient.mk (I ^ (n + 1)) a) = 1 := by
      rw [← hu_raw, hd, ← hu]
      exact u.inv_mul
    refine ⟨a - v * d, ?_, ?_, ?_⟩
    · have hsq : (Ideal.Quotient.mk (I ^ (n + 1)) (-(v * d))) ^ 2 = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, neg_sq, mul_pow]
        have hv2 : v ^ 2 ∈ I ^ (n + 1) := by
          have h1 : v ^ 2 ∈ (I ^ n) ^ 2 := Ideal.pow_mem_pow hv_mem 2
          rw [← pow_mul] at h1
          exact Ideal.pow_le_pow_right (by omega : n + 1 ≤ n * 2) h1
        exact Ideal.mul_mem_right _ _ hv2
      have heq_add : Ideal.Quotient.mk (I ^ (n + 1)) (a - v * d) =
          Ideal.Quotient.mk (I ^ (n + 1)) a + Ideal.Quotient.mk (I ^ (n + 1)) (-(v * d)) := by
        rw [← map_add, sub_eq_add_neg]
      rw [heq_add, poly_eval_add_of_sq_eq_zero _ _ _ hsq, map_neg, map_mul, ← hv]
      calc Ideal.Quotient.mk (I ^ (n + 1)) v +
            (P.map (AdicCompletion.evalₐ I (n + 1)).toRingHom).derivative.eval
              (Ideal.Quotient.mk (I ^ (n + 1)) a) *
            -(Ideal.Quotient.mk (I ^ (n + 1)) v * Ideal.Quotient.mk (I ^ (n + 1)) d)
          = Ideal.Quotient.mk (I ^ (n + 1)) v -
            Ideal.Quotient.mk (I ^ (n + 1)) v *
              (Ideal.Quotient.mk (I ^ (n + 1)) d *
                (P.map (AdicCompletion.evalₐ I (n + 1)).toRingHom).derivative.eval
                  (Ideal.Quotient.mk (I ^ (n + 1)) a)) := by ring
        _ = 0 := by rw [hdu, mul_one, sub_self]
    · rw [map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hv_mem, zero_mul, sub_zero]
    · have hvI : v ∈ I := Ideal.pow_le_self (by omega : n ≠ 0) hv_mem
      rw [map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hvI, zero_mul, sub_zero, ha_mod]
  have hbase1 :
      (P.map (AdicCompletion.evalₐ I 1).toRingHom).eval (Ideal.Quotient.mk (I ^ 1) a₀) = 0 := by
    have h := hfactor_one 1 le_rfl a₀
    rw [heIa₀, hroot] at h
    have hfac0 : Ideal.Quotient.factor (Ideal.pow_le_self (by norm_num : 1 ≠ 0))
        ((P.map (AdicCompletion.evalₐ I 1).toRingHom).eval (Ideal.Quotient.mk (I ^ 1) a₀)) = 0 :=
      eI.injective (by simpa using h.symm)
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
      ((P.map (AdicCompletion.evalₐ I 1).toRingHom).eval (Ideal.Quotient.mk (I ^ 1) a₀))
    rw [← hw, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hfac0
    rw [← hw, Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact hfac0
  let SeqType (n : ℕ) :=
    { a : A // (1 ≤ n → (P.map (AdicCompletion.evalₐ I n).toRingHom).eval
        (Ideal.Quotient.mk (I ^ n) a) = 0) ∧ Ideal.Quotient.mk I a = Ideal.Quotient.mk I a₀ }
  let build : ∀ n : ℕ, SeqType n := fun n =>
    Nat.rec (⟨a₀, ⟨fun h => absurd h (by decide), rfl⟩⟩ : SeqType 0)
      (fun k prev =>
        if hk : 1 ≤ k then
          let next := Classical.choose (hstep k hk prev.1 (prev.2.1 hk) prev.2.2)
          have hspec := Classical.choose_spec (hstep k hk prev.1 (prev.2.1 hk) prev.2.2)
          ⟨next, fun _ => hspec.1, hspec.2.2⟩
        else
          ⟨a₀, fun _ => by
            have hk0 : k = 0 := by omega
            subst hk0
            exact hbase1, rfl⟩) n
  let seq : ℕ → A := fun n => (build n).1
  have hseq_step : ∀ n : ℕ, Ideal.Quotient.mk (I ^ n) (seq (n + 1)) =
      Ideal.Quotient.mk (I ^ n) (seq n) := by
    intro n
    by_cases hn : 1 ≤ n
    · dsimp only [seq, build]
      rw [dif_pos hn]
      exact (Classical.choose_spec (hstep n hn (build n).1 ((build n).2.1 hn) (build n).2.2)).2.1
    · have hn0 : n = 0 := by omega
      subst hn0
      have htop : (I ^ 0 : Ideal A) = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
      have : Subsingleton (A ⧸ I ^ 0) := by
        rw [htop]
        infer_instance
      exact Subsingleton.elim _ _
  have hcauchy : AdicCompletion.IsAdicCauchy I A seq := by
    intro m n hmn
    have hsmul : (I ^ m • (⊤ : Submodule A A) : Ideal A) = I ^ m := by simp
    rw [SModEq.sub_mem, hsmul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    induction hmn with
    | refl => rfl
    | @step k hmk ih =>
      have hfac := congrArg (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmk)) (hseq_step k)
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at hfac
      exact ih.trans hfac.symm
  let r_seq : AdicCompletion.AdicCauchySequence I A := ⟨seq, hcauchy⟩
  let r : AdicCompletion I A := AdicCompletion.mkₐ I r_seq
  refine ⟨r, ?_, ?_⟩
  · apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_zero]
    change (AdicCompletion.evalₐ I n).toRingHom (P.eval r) = 0
    rw [← Polynomial.eval_map_apply]
    change (P.map (AdicCompletion.evalₐ I n).toRingHom).eval
      (AdicCompletion.evalₐ I n (AdicCompletion.mkₐ I r_seq)) = 0
    rw [AdicCompletion.evalₐ_mkₐ]
    cases n with
    | zero =>
      have htop : (I ^ 0 : Ideal A) = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
      have : Subsingleton (A ⧸ I ^ 0) := by
        rw [htop]
        infer_instance
      exact Subsingleton.elim _ _
    | succ k =>
      exact (build (k + 1)).2.1 (Nat.succ_pos k)
  · have h1 : AdicCompletion.evalOneₐ I r = Ideal.Quotient.mk I (seq 1) := by
      change Ideal.Quotient.factor (show I ^ 1 ≤ I by simp)
        (AdicCompletion.evalₐ I 1 (AdicCompletion.mkₐ I r_seq)) = _
      rw [AdicCompletion.evalₐ_mkₐ, Ideal.Quotient.factor_mk]
    rw [h1, (build 1).2.2, heIa₀]

structure PartialSection (B : Type*) [CommRing B] (K : Type*) [Field K] (π : B →+* K) where
  sub : Subfield K
  toFun : sub →+* B
  comp_eq : ∀ a : sub, π (toFun a) = a.1

lemma exists_section_adicCompletion (eI : A ⧸ I ≃+* K) :
    ∃ s : K →+* AdicCompletion I A,
      (eI.toRingHom.comp (AdicCompletion.evalOneₐ I).toRingHom).comp s = RingHom.id K := by
  let B := AdicCompletion I A
  let π : B →+* K := eI.toRingHom.comp (AdicCompletion.evalOneₐ I).toRingHom
  have hπ_surj : Function.Surjective π :=
    eI.surjective.comp (AdicCompletion.evalOneₐ_surjective I)
  have hunit : ∀ x : B, π x ≠ 0 → IsUnit x := fun x hx => isUnit_of_pi_ne_zero eI hx
  let lePS : PartialSection B K π → PartialSection B K π → Prop := fun s₁ s₂ =>
    ∃ h : s₁.sub ≤ s₂.sub, ∀ a : s₁.sub, s₂.toFun ⟨a.1, h a.2⟩ = s₁.toFun a
  have hle_refl : ∀ s, lePS s s := fun s => ⟨le_rfl, fun _ => rfl⟩
  have hle_trans : ∀ s₁ s₂ s₃, lePS s₁ s₂ → lePS s₂ s₃ → lePS s₁ s₃ := by
    rintro s₁ s₂ s₃ ⟨h12, hf12⟩ ⟨h23, hf23⟩
    exact ⟨le_trans h12 h23, fun a => by rw [hf23 ⟨a.1, h12 a.2⟩, hf12 a]⟩
  have hbase : Nonempty (PartialSection B K π) := by
    let qToB : ℚ →+* B := IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Int.castRingHom B)
      (fun z => by
        apply hunit
        change π (z.1 : B) ≠ 0
        rw [map_intCast]
        exact Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp z.2))
    have hq_comp : ∀ q : ℚ, π (qToB q) = (q : K) := by
      intro q
      have hcomp : π.comp qToB = Rat.castHom K := by
        apply IsLocalization.ringHom_ext (M := nonZeroDivisors ℤ)
        ext z
        simp only [RingHom.comp_apply]
        have hz : qToB (algebraMap ℤ ℚ z) = (z : B) :=
          IsLocalization.lift_eq (M := nonZeroDivisors ℤ) (g := Int.castRingHom B) _ z
        rw [hz, map_intCast]
        simp
      exact RingHom.congr_fun hcomp q
    have hbot_mem : ∀ a : (⊥ : Subfield K), ∃ q : ℚ, (q : K) = a.1 := by
      intro a
      let Rq : Subfield K := (Rat.castHom K).fieldRange
      have hle : (⊥ : Subfield K) ≤ Rq := bot_le
      exact hle a.2
    choose qOf hqOf using hbot_mem
    have hq_unique : ∀ (a : (⊥ : Subfield K)) (q : ℚ), (q : K) = a.1 → qOf a = q := by
      intro a q hq
      exact Rat.cast_injective ((hqOf a).trans hq.symm)
    refine ⟨⟨⊥, {
      toFun := fun a => qToB (qOf a)
      map_one' := by
        rw [hq_unique 1 1 (by simp), map_one]
      map_mul' := fun a b => by
        rw [hq_unique (a * b) (qOf a * qOf b) (by push_cast; rw [hqOf a, hqOf b]), map_mul]
      map_zero' := by
        rw [hq_unique 0 0 (by simp), map_zero]
      map_add' := fun a b => by
        rw [hq_unique (a + b) (qOf a + qOf b) (by push_cast; rw [hqOf a, hqOf b]), map_add]
    }, fun a => by
      change π (qToB (qOf a)) = a.1
      rw [hq_comp, hqOf a]⟩⟩
  have hzorn : ∃ m : PartialSection B K π, ∀ s : PartialSection B K π, lePS m s → lePS s m := by
    let : Preorder (PartialSection B K π) :=
      { le := lePS
        le_refl := hle_refl
        le_trans := hle_trans }
    apply zorn_le (α := PartialSection B K π)
    intro c hc
    by_cases hce : c.Nonempty
    · have hmem_tot : ∀ {s₁ s₂ : PartialSection B K π}, s₁ ∈ c → s₂ ∈ c →
          lePS s₁ s₂ ∨ lePS s₂ s₁ := fun {s₁ s₂} h1 h2 => by
        by_cases heq : s₁ = s₂
        · exact Or.inl (heq ▸ hle_refl s₁)
        · exact hc h1 h2 heq
      rcases hce with ⟨s₀, hs₀⟩
      let S : Subfield K :=
        { carrier := {x : K | ∃ s ∈ c, x ∈ s.sub}
          zero_mem' := ⟨s₀, hs₀, s₀.sub.zero_mem⟩
          one_mem' := ⟨s₀, hs₀, s₀.sub.one_mem⟩
          add_mem' := by
            rintro x y ⟨s₁, hs₁, hx⟩ ⟨s₂, hs₂, hy⟩
            rcases hmem_tot hs₁ hs₂ with ⟨h12, _⟩ | ⟨h21, _⟩
            · exact ⟨s₂, hs₂, s₂.sub.add_mem (h12 hx) hy⟩
            · exact ⟨s₁, hs₁, s₁.sub.add_mem hx (h21 hy)⟩
          neg_mem' := by
            rintro x ⟨s₁, hs₁, hx⟩
            exact ⟨s₁, hs₁, s₁.sub.neg_mem hx⟩
          mul_mem' := by
            rintro x y ⟨s₁, hs₁, hx⟩ ⟨s₂, hs₂, hy⟩
            rcases hmem_tot hs₁ hs₂ with ⟨h12, _⟩ | ⟨h21, _⟩
            · exact ⟨s₂, hs₂, s₂.sub.mul_mem (h12 hx) hy⟩
            · exact ⟨s₁, hs₁, s₁.sub.mul_mem hx (h21 hy)⟩
          inv_mem' := by
            rintro x ⟨s₁, hs₁, hx⟩
            exact ⟨s₁, hs₁, s₁.sub.inv_mem hx⟩ }
      have hagree : ∀ {s₁ s₂ : PartialSection B K π}, s₁ ∈ c → s₂ ∈ c →
          ∀ (x : K) (h1 : x ∈ s₁.sub) (h2 : x ∈ s₂.sub),
          s₁.toFun ⟨x, h1⟩ = s₂.toFun ⟨x, h2⟩ := by
        intro s₁ s₂ hs₁ hs₂ x h1 h2
        rcases hmem_tot hs₁ hs₂ with ⟨h12, hf12⟩ | ⟨h21, hf21⟩
        · exact (hf12 ⟨x, h1⟩).symm
        · exact hf21 ⟨x, h2⟩
      let f_val : S → B := fun a =>
        (Classical.choose a.2).toFun ⟨a.1, (Classical.choose_spec a.2).2⟩
      have hf_eq : ∀ (a : S) (s : PartialSection B K π) (hs : s ∈ c) (ha : a.1 ∈ s.sub),
          f_val a = s.toFun ⟨a.1, ha⟩ := by
        intro a s hs ha
        exact hagree (Classical.choose_spec a.2).1 hs a.1 (Classical.choose_spec a.2).2 ha
      let fHom : S →+* B :=
        { toFun := f_val
          map_one' := by
            rw [hf_eq 1 s₀ hs₀ s₀.sub.one_mem]
            exact map_one s₀.toFun
          map_zero' := by
            rw [hf_eq 0 s₀ hs₀ s₀.sub.zero_mem]
            exact map_zero s₀.toFun
          map_add' := fun a b => by
            rcases a.2 with ⟨s₁, hs₁, ha⟩
            rcases b.2 with ⟨s₂, hs₂, hb⟩
            rcases hmem_tot hs₁ hs₂ with ⟨h12, _⟩ | ⟨h21, _⟩
            · rw [hf_eq (a + b) s₂ hs₂ (s₂.sub.add_mem (h12 ha) hb),
                hf_eq a s₂ hs₂ (h12 ha), hf_eq b s₂ hs₂ hb]
              exact map_add s₂.toFun ⟨a.1, h12 ha⟩ ⟨b.1, hb⟩
            · rw [hf_eq (a + b) s₁ hs₁ (s₁.sub.add_mem ha (h21 hb)),
                hf_eq a s₁ hs₁ ha, hf_eq b s₁ hs₁ (h21 hb)]
              exact map_add s₁.toFun ⟨a.1, ha⟩ ⟨b.1, h21 hb⟩
          map_mul' := fun a b => by
            rcases a.2 with ⟨s₁, hs₁, ha⟩
            rcases b.2 with ⟨s₂, hs₂, hb⟩
            rcases hmem_tot hs₁ hs₂ with ⟨h12, _⟩ | ⟨h21, _⟩
            · rw [hf_eq (a * b) s₂ hs₂ (s₂.sub.mul_mem (h12 ha) hb),
                hf_eq a s₂ hs₂ (h12 ha), hf_eq b s₂ hs₂ hb]
              exact map_mul s₂.toFun ⟨a.1, h12 ha⟩ ⟨b.1, hb⟩
            · rw [hf_eq (a * b) s₁ hs₁ (s₁.sub.mul_mem ha (h21 hb)),
                hf_eq a s₁ hs₁ ha, hf_eq b s₁ hs₁ (h21 hb)]
              exact map_mul s₁.toFun ⟨a.1, ha⟩ ⟨b.1, h21 hb⟩ }
      refine ⟨⟨S, fHom, fun a => (Classical.choose a.2).comp_eq _⟩, fun s hs => ?_⟩
      refine ⟨fun x hx => ⟨s, hs, hx⟩, fun a => ?_⟩
      exact hf_eq ⟨a.1, ⟨s, hs, a.2⟩⟩ s hs a.2
    · rcases hbase with ⟨s₀⟩
      exact ⟨s₀, fun s hs => (hce ⟨s, hs⟩).elim⟩
  rcases hzorn with ⟨m, hm_max⟩
  have hm_top : m.sub = ⊤ := by
    rw [eq_top_iff]
    intro α _
    by_contra hα_not
    by_cases halg : ∃ P : Polynomial m.sub, P ≠ 0 ∧ P.eval₂ m.sub.subtype α = 0
    · have halg' : IsAlgebraic m.sub α := by
        rcases halg with ⟨P, hP0, hPev⟩
        exact ⟨P, hP0, hPev⟩
      let P := minpoly m.sub α
      have hP_irr : Irreducible P := minpoly.irreducible halg'.isIntegral
      have hP_sep : P.Separable := hP_irr.separable
      have hP_root : (P.map m.sub.subtype).eval α = 0 := by
        rw [Polynomial.eval_map]
        exact minpoly.aeval m.sub α
      have hP_deriv : (P.map m.sub.subtype).derivative.eval α ≠ 0 := by
        rcases hP_sep with ⟨U, V, hUV⟩
        intro hzero
        have h1 := congrArg (Polynomial.eval₂ m.sub.subtype α) hUV
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
          Polynomial.eval₂_one] at h1
        have hPa : P.eval₂ m.sub.subtype α = 0 := minpoly.aeval m.sub α
        have hPda : P.derivative.eval₂ m.sub.subtype α = 0 := by
          rwa [← Polynomial.eval_map, ← Polynomial.derivative_map]
        rw [hPa, hPda, mul_zero, mul_zero, add_zero] at h1
        exact zero_ne_one h1
      have hmap_eq : (P.map m.toFun).map π = P.map m.sub.subtype := by
        rw [Polynomial.map_map]
        congr 1
        ext a
        exact m.comp_eq a
      obtain ⟨b, hb_root, hb_pi⟩ := hensel_lift eI (P.map m.toFun) α
        (by rw [hmap_eq]; exact hP_root)
        (by rw [hmap_eq]; exact hP_deriv)
      have hb_eval : P.eval₂ m.toFun b = 0 := by
        rwa [← Polynomial.eval_map]
      let K' : Subfield K :=
        { carrier := {x : K | ∃ Q : Polynomial m.sub, Q.eval₂ m.sub.subtype α = x}
          zero_mem' := ⟨0, by simp⟩
          one_mem' := ⟨1, by simp⟩
          add_mem' := by
            rintro x y ⟨Q₁, rfl⟩ ⟨Q₂, rfl⟩
            exact ⟨Q₁ + Q₂, by simp⟩
          neg_mem' := by
            rintro x ⟨Q, rfl⟩
            exact ⟨-Q, by simp⟩
          mul_mem' := by
            rintro x y ⟨Q₁, rfl⟩ ⟨Q₂, rfl⟩
            exact ⟨Q₁ * Q₂, by simp⟩
          inv_mem' := by
            rintro x ⟨Q, rfl⟩
            by_cases hQ0 : Q.eval₂ m.sub.subtype α = 0
            · rw [hQ0, inv_zero]
              exact ⟨0, by simp⟩
            · have hndvd : ¬ P ∣ Q := by
                intro hdvd
                rcases hdvd with ⟨R, rfl⟩
                rw [Polynomial.eval₂_mul, show P.eval₂ m.sub.subtype α = 0 from minpoly.aeval m.sub α,
                  zero_mul] at hQ0
                exact hQ0 rfl
              have hcop : IsCoprime P Q :=
                hP_irr.coprime_iff_not_dvd.mpr hndvd
              rcases hcop with ⟨U, V, hUV⟩
              refine ⟨V, ?_⟩
              have h1 := congrArg (Polynomial.eval₂ m.sub.subtype α) hUV
              rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
                Polynomial.eval₂_one,
                show P.eval₂ m.sub.subtype α = 0 from minpoly.aeval m.sub α,
                mul_zero, zero_add] at h1
              exact eq_inv_of_mul_eq_one_left h1 }
      have hwell : ∀ Q₁ Q₂ : Polynomial m.sub,
          Q₁.eval₂ m.sub.subtype α = Q₂.eval₂ m.sub.subtype α →
          Q₁.eval₂ m.toFun b = Q₂.eval₂ m.toFun b := by
        intro Q₁ Q₂ heq
        have hsub0 : (Q₁ - Q₂).eval₂ m.sub.subtype α = 0 := by
          rw [Polynomial.eval₂_sub, heq, sub_self]
        obtain ⟨R, hR⟩ := minpoly.dvd m.sub α hsub0
        have hdiff : (Q₁ - Q₂).eval₂ m.toFun b = 0 := by
          rw [hR, Polynomial.eval₂_mul, hb_eval, zero_mul]
        rw [Polynomial.eval₂_sub, sub_eq_zero] at hdiff
        exact hdiff
      let f' : K' →+* B :=
        { toFun := fun x => (Classical.choose x.2).eval₂ m.toFun b
          map_one' := by
            have := hwell (Classical.choose (K'.one_mem)) 1
              ((Classical.choose_spec (K'.one_mem)).trans (by simp))
            simpa using this
          map_zero' := by
            have := hwell (Classical.choose (K'.zero_mem)) 0
              ((Classical.choose_spec (K'.zero_mem)).trans (by simp))
            simpa using this
          map_add' := fun x y => by
            have := hwell (Classical.choose (x + y).2) (Classical.choose x.2 + Classical.choose y.2)
              ((Classical.choose_spec (x + y).2).trans (by
                rw [Polynomial.eval₂_add, Classical.choose_spec x.2, Classical.choose_spec y.2]; rfl))
            simpa using this
          map_mul' := fun x y => by
            have := hwell (Classical.choose (x * y).2) (Classical.choose x.2 * Classical.choose y.2)
              ((Classical.choose_spec (x * y).2).trans (by
                rw [Polynomial.eval₂_mul, Classical.choose_spec x.2, Classical.choose_spec y.2]; rfl))
            simpa using this }
      have hcomp' : ∀ x : K', π (f' x) = x.1 := by
        intro x
        change π ((Classical.choose x.2).eval₂ m.toFun b) = x.1
        have hb_pi' : π b = α := hb_pi
        rw [Polynomial.hom_eval₂, hb_pi']
        have hring : π.comp m.toFun = m.sub.subtype := by
          ext a
          exact m.comp_eq a
        rw [hring]
        exact Classical.choose_spec x.2
      let m' : PartialSection B K π := ⟨K', f', hcomp'⟩
      have hle : lePS m m' := by
        refine ⟨fun a ha => ⟨Polynomial.C ⟨a, ha⟩, by simp⟩, fun a => ?_⟩
        have hmem : a.1 ∈ K' := ⟨Polynomial.C a, by simp⟩
        change Polynomial.eval₂ m.toFun b (Classical.choose hmem) = m.toFun a
        have hspec : (Classical.choose hmem).eval₂ m.sub.subtype α = a.1 :=
          Classical.choose_spec hmem
        have := hwell (Classical.choose hmem) (Polynomial.C a) (hspec.trans (by simp))
        simpa using this
      have hαK' : α ∈ K' := ⟨Polynomial.X, by simp⟩
      exact hα_not ((hm_max m' hle).1 hαK')
    · push Not at halg
      obtain ⟨b, hb_pi⟩ := hπ_surj α
      let evK : Polynomial m.sub →+* K := Polynomial.eval₂RingHom m.sub.subtype α
      let evB : Polynomial m.sub →+* B := Polynomial.eval₂RingHom m.toFun b
      have hevK_inj : Function.Injective evK := by
        rw [injective_iff_map_eq_zero]
        intro P hP
        by_contra hP0
        exact halg P hP0 hP
      have hpi_evB : ∀ P : Polynomial m.sub, π (evB P) = evK P := by
        intro P
        change π (P.eval₂ m.toFun b) = P.eval₂ m.sub.subtype α
        rw [Polynomial.hom_eval₂, hb_pi]
        have hring : π.comp m.toFun = m.sub.subtype := by
          ext a
          exact m.comp_eq a
        rw [hring]
      have hevB_unit : ∀ P : Polynomial m.sub, P ≠ 0 → IsUnit (evB P) := by
        intro P hP0
        apply hunit
        rw [hpi_evB]
        exact halg P hP0
      let K' : Subfield K :=
        { carrier := {x : K | ∃ P Q : Polynomial m.sub, Q ≠ 0 ∧ x = evK P / evK Q}
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          add_mem' := by
            rintro x y ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
            refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
            have h1 : evK Q₁ ≠ 0 := halg Q₁ hQ₁
            have h2 : evK Q₂ ≠ 0 := halg Q₂ hQ₂
            rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h1 h2]
            ring
          neg_mem' := by
            rintro x ⟨P, Q, hQ, rfl⟩
            exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩
          mul_mem' := by
            rintro x y ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
            exact ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, by rw [map_mul, map_mul, div_mul_div_comm]⟩
          inv_mem' := by
            rintro x ⟨P, Q, hQ, rfl⟩
            by_cases hP0 : P = 0
            · subst hP0
              exact ⟨0, 1, one_ne_zero, by simp⟩
            · exact ⟨Q, P, hP0, by rw [inv_div]⟩ }
      let invB : ∀ Q : Polynomial m.sub, Q ≠ 0 → B := fun Q hQ =>
        ((hevB_unit Q hQ).unit⁻¹ : Bˣ).1
      have hinvB_mul : ∀ (Q : Polynomial m.sub) (hQ : Q ≠ 0), evB Q * invB Q hQ = 1 :=
        fun Q hQ => (hevB_unit Q hQ).unit.mul_inv
      have hwell : ∀ (P₁ Q₁ P₂ Q₂ : Polynomial m.sub) (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0),
          evK P₁ / evK Q₁ = evK P₂ / evK Q₂ →
          evB P₁ * invB Q₁ hQ₁ = evB P₂ * invB Q₂ hQ₂ := by
        intro P₁ Q₁ P₂ Q₂ hQ₁ hQ₂ heq
        have h1 : evK Q₁ ≠ 0 := halg Q₁ hQ₁
        have h2 : evK Q₂ ≠ 0 := halg Q₂ hQ₂
        have hcrossK : evK (P₁ * Q₂) = evK (P₂ * Q₁) := by
          rw [map_mul, map_mul]
          exact (div_eq_div_iff h1 h2).mp heq
        have hcross : P₁ * Q₂ = P₂ * Q₁ := hevK_inj hcrossK
        have hcrossB : evB P₁ * evB Q₂ = evB P₂ * evB Q₁ := by
          rw [← map_mul, ← map_mul, hcross]
        calc evB P₁ * invB Q₁ hQ₁
            = evB P₁ * invB Q₁ hQ₁ * 1 := (mul_one _).symm
          _ = evB P₁ * invB Q₁ hQ₁ * (evB Q₂ * invB Q₂ hQ₂) := by rw [hinvB_mul Q₂ hQ₂]
          _ = (evB P₁ * evB Q₂) * invB Q₁ hQ₁ * invB Q₂ hQ₂ := by ring
          _ = (evB P₂ * evB Q₁) * invB Q₁ hQ₁ * invB Q₂ hQ₂ := by rw [hcrossB]
          _ = evB P₂ * (evB Q₁ * invB Q₁ hQ₁) * invB Q₂ hQ₂ := by ring
          _ = evB P₂ * invB Q₂ hQ₂ := by rw [hinvB_mul Q₁ hQ₁, mul_one]
      let evalFrac : K' → B := fun x =>
        let P := Classical.choose x.2
        let Q := Classical.choose (Classical.choose_spec x.2)
        have hspec := Classical.choose_spec (Classical.choose_spec x.2)
        evB P * invB Q hspec.1
      have hevalFrac_eq : ∀ (x : K') (P Q : Polynomial m.sub) (hQ : Q ≠ 0),
          x.1 = evK P / evK Q → evalFrac x = evB P * invB Q hQ := by
        intro x P Q hQ hx
        dsimp only [evalFrac]
        have hspec := Classical.choose_spec (Classical.choose_spec x.2)
        exact hwell _ _ P Q hspec.1 hQ (hspec.2.symm.trans hx)
      let f' : K' →+* B :=
        { toFun := evalFrac
          map_one' := by
            rw [hevalFrac_eq 1 1 1 one_ne_zero (by simp)]
            simpa using hinvB_mul 1 one_ne_zero
          map_zero' := by
            rw [hevalFrac_eq 0 0 1 one_ne_zero (by simp)]
            simp
          map_add' := fun x y => by
            rcases x.2 with ⟨P₁, Q₁, hQ₁, hx⟩
            rcases y.2 with ⟨P₂, Q₂, hQ₂, hy⟩
            have h1 : evK Q₁ ≠ 0 := halg Q₁ hQ₁
            have h2 : evK Q₂ ≠ 0 := halg Q₂ hQ₂
            rw [hevalFrac_eq x P₁ Q₁ hQ₁ hx, hevalFrac_eq y P₂ Q₂ hQ₂ hy,
              hevalFrac_eq (x + y) (P₁ * Q₂ + P₂ * Q₁) (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂) (by
                change x.1 + y.1 = _
                rw [hx, hy, map_add, map_mul, map_mul, map_mul, div_add_div _ _ h1 h2]
                ring)]
            have hinv_prod : invB (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂) =
                invB Q₁ hQ₁ * invB Q₂ hQ₂ := by
              have hmul : evB (Q₁ * Q₂) * (invB Q₁ hQ₁ * invB Q₂ hQ₂) = 1 := by
                rw [map_mul]
                calc evB Q₁ * evB Q₂ * (invB Q₁ hQ₁ * invB Q₂ hQ₂)
                    = (evB Q₁ * invB Q₁ hQ₁) * (evB Q₂ * invB Q₂ hQ₂) := by ring
                  _ = 1 := by rw [hinvB_mul Q₁ hQ₁, hinvB_mul Q₂ hQ₂, mul_one]
              calc invB (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂)
                  = invB (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂) * 1 := (mul_one _).symm
                _ = invB (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂) *
                    (evB (Q₁ * Q₂) * (invB Q₁ hQ₁ * invB Q₂ hQ₂)) := by rw [hmul]
                _ = (evB (Q₁ * Q₂) * invB (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂)) *
                    (invB Q₁ hQ₁ * invB Q₂ hQ₂) := by ring
                _ = invB Q₁ hQ₁ * invB Q₂ hQ₂ := by
                    rw [hinvB_mul (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂), one_mul]
            rw [hinv_prod, map_add, map_mul, map_mul]
            calc (evB P₁ * evB Q₂ + evB P₂ * evB Q₁) * (invB Q₁ hQ₁ * invB Q₂ hQ₂)
                = evB P₁ * invB Q₁ hQ₁ * (evB Q₂ * invB Q₂ hQ₂) +
                  evB P₂ * invB Q₂ hQ₂ * (evB Q₁ * invB Q₁ hQ₁) := by ring
              _ = evB P₁ * invB Q₁ hQ₁ + evB P₂ * invB Q₂ hQ₂ := by
                  rw [hinvB_mul Q₁ hQ₁, hinvB_mul Q₂ hQ₂, mul_one, mul_one]
          map_mul' := fun x y => by
            rcases x.2 with ⟨P₁, Q₁, hQ₁, hx⟩
            rcases y.2 with ⟨P₂, Q₂, hQ₂, hy⟩
            rw [hevalFrac_eq x P₁ Q₁ hQ₁ hx, hevalFrac_eq y P₂ Q₂ hQ₂ hy,
              hevalFrac_eq (x * y) (P₁ * P₂) (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂) (by
                change x.1 * y.1 = _
                rw [hx, hy, map_mul, map_mul, div_mul_div_comm])]
            have hinv_prod : invB (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂) =
                invB Q₁ hQ₁ * invB Q₂ hQ₂ := by
              have hmul : evB (Q₁ * Q₂) * (invB Q₁ hQ₁ * invB Q₂ hQ₂) = 1 := by
                rw [map_mul]
                calc evB Q₁ * evB Q₂ * (invB Q₁ hQ₁ * invB Q₂ hQ₂)
                    = (evB Q₁ * invB Q₁ hQ₁) * (evB Q₂ * invB Q₂ hQ₂) := by ring
                  _ = 1 := by rw [hinvB_mul Q₁ hQ₁, hinvB_mul Q₂ hQ₂, mul_one]
              calc invB (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂)
                  = invB (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂) * 1 := (mul_one _).symm
                _ = invB (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂) *
                    (evB (Q₁ * Q₂) * (invB Q₁ hQ₁ * invB Q₂ hQ₂)) := by rw [hmul]
                _ = (evB (Q₁ * Q₂) * invB (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂)) *
                    (invB Q₁ hQ₁ * invB Q₂ hQ₂) := by ring
                _ = invB Q₁ hQ₁ * invB Q₂ hQ₂ := by
                    rw [hinvB_mul (Q₁ * Q₂) (mul_ne_zero hQ₁ hQ₂), one_mul]
            rw [hinv_prod, map_mul]
            ring }
      have hcomp' : ∀ x : K', π (f' x) = x.1 := by
        intro x
        rcases x.2 with ⟨P, Q, hQ, hx⟩
        change π (evalFrac x) = x.1
        rw [hevalFrac_eq x P Q hQ hx, map_mul, hpi_evB, hx]
        have h1 : evK Q * π (invB Q hQ) = 1 := by
          rw [← hpi_evB, ← map_mul, hinvB_mul Q hQ, map_one]
        have hq0 : evK Q ≠ 0 := halg Q hQ
        rw [eq_div_iff hq0]
        calc evK P * π (invB Q hQ) * evK Q = evK P * (evK Q * π (invB Q hQ)) := by ring
          _ = evK P := by rw [h1, mul_one]
      let m' : PartialSection B K π := ⟨K', f', hcomp'⟩
      have hle : lePS m m' := by
        refine ⟨fun a ha => ⟨Polynomial.C ⟨a, ha⟩, 1, one_ne_zero, by simp [evK]⟩, fun a => ?_⟩
        change evalFrac ⟨a.1, _⟩ = m.toFun a
        rw [hevalFrac_eq ⟨a.1, _⟩ (Polynomial.C a) 1 one_ne_zero (by simp [evK])]
        have hinv1 : invB 1 one_ne_zero = 1 := by
          have := hinvB_mul 1 one_ne_zero
          simpa using this
        rw [hinv1, mul_one]
        simp [evB]
      have hαK' : α ∈ K' := ⟨Polynomial.X, 1, one_ne_zero, by simp [evK]⟩
      exact hα_not ((hm_max m' hle).1 hαK')
  let eTop : K ≃+* m.sub :=
    Subfield.topEquiv.symm.trans
      (RingEquiv.subringCongr (congrArg Subfield.toSubring hm_top.symm))
  refine ⟨m.toFun.comp eTop.toRingHom, ?_⟩
  ext x
  change π (m.toFun (eTop x)) = x
  rw [m.comp_eq]
  rfl

end GeneralAdicSection

lemma padicComplex_norm_p (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' p (p : ℚ_[p])
  rw [Padic.norm_p] at h
  change ‖algebraMap ℚ_[p] ℂ_[p] (p : ℚ_[p])‖ = (p : ℝ)⁻¹ at h
  rwa [map_natCast] at h

lemma padicComplex_norm_le_one_iff (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) :
    ‖x‖ ≤ 1 ↔ x ∈ 𝓞_ℂ_[p] := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def]
  have h1 : (1 : ℝ) = ((Valuation.RankOne.hom (PadicComplex.valued p).v 1 : NNReal) : ℝ) := by
    simp
  rw [h1, NNReal.coe_le_coe, (Valuation.RankOne.strictMono (PadicComplex.valued p).v).le_iff_le,
    Valuation.restrict_le_one_iff]
  rfl

lemma padicComplexOfLoc_bijective (p : ℕ) [Fact p.Prime] :
    Function.Bijective (padicComplexOfLoc p) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : 𝓞_ℂ_[p]) x
    have hmul : padicComplexOfLoc p (x * algebraMap 𝓞_ℂ_[p] (Localization.Away (p : 𝓞_ℂ_[p]))
        (p : 𝓞_ℂ_[p]) ^ n) = 0 := by
      rw [map_mul, hx, zero_mul]
    rw [ha] at hmul
    have ha0 : (a : ℂ_[p]) = 0 := by
      simpa [padicComplexOfLoc] using hmul
    have ha0' : a = 0 := Subtype.ext ha0
    rw [ha0', map_zero] at ha
    have hunit : IsUnit (algebraMap 𝓞_ℂ_[p] (Localization.Away (p : 𝓞_ℂ_[p])) (p : 𝓞_ℂ_[p]) ^ n) :=
      (IsLocalization.Away.algebraMap_isUnit (p : 𝓞_ℂ_[p])).pow n
    exact hunit.mul_left_eq_zero.mp ha
  · intro z
    have hp_gt : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hp_gt) ‖z‖).exists
    have hmem : (p : ℂ_[p]) ^ n * z ∈ 𝓞_ℂ_[p] := by
      rw [← padicComplex_norm_le_one_iff, norm_mul, norm_pow, padicComplex_norm_p]
      have hppos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
      rw [inv_pow, ← div_eq_inv_mul]
      exact (div_le_one hppos).mpr hn
    let a : 𝓞_ℂ_[p] := ⟨(p : ℂ_[p]) ^ n * z, hmem⟩
    let pO : Submonoid.powers (p : 𝓞_ℂ_[p]) := ⟨(p : 𝓞_ℂ_[p]) ^ n, ⟨n, rfl⟩⟩
    refine ⟨IsLocalization.mk' (Localization.Away (p : 𝓞_ℂ_[p])) a pO, ?_⟩
    have hmk : algebraMap 𝓞_ℂ_[p] (Localization.Away (p : 𝓞_ℂ_[p])) ((p : 𝓞_ℂ_[p]) ^ n) *
        IsLocalization.mk' (Localization.Away (p : 𝓞_ℂ_[p])) a pO =
        algebraMap 𝓞_ℂ_[p] (Localization.Away (p : 𝓞_ℂ_[p])) a :=
      IsLocalization.mk'_spec' (Localization.Away (p : 𝓞_ℂ_[p])) a pO
    have happ := congrArg (padicComplexOfLoc p) hmk
    rw [map_mul] at happ
    have h1 : padicComplexOfLoc p (algebraMap 𝓞_ℂ_[p] _ ((p : 𝓞_ℂ_[p]) ^ n)) = (p : ℂ_[p]) ^ n := by
      simp [padicComplexOfLoc]
    have h2 : padicComplexOfLoc p (algebraMap 𝓞_ℂ_[p] _ a) = (p : ℂ_[p]) ^ n * z := by
      simp [padicComplexOfLoc, a]
    rw [h1, h2] at happ
    exact mul_left_cancel₀ (pow_ne_zero n hp0) happ

lemma fontaineThetaInvertP_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (fontaineThetaInvertP 𝓞_ℂ_[p] p) := by
  have hp : p.Prime := Fact.out
  have hfrob : Function.Surjective (frobenius (ModP 𝓞_ℂ_[p] p) p) := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ_[p]) hp.pos
    have hxmem : x ∈ 𝓞_ℂ_[p] := by
      rw [← padicComplex_norm_le_one_iff]
      apply (pow_le_one_iff_of_nonneg (norm_nonneg x) hp.ne_zero).mp
      rw [← norm_pow, hx]
      exact (padicComplex_norm_le_one_iff p y.1).mpr y.2
    refine ⟨Ideal.Quotient.mk _ ⟨x, hxmem⟩, ?_⟩
    rw [frobenius_def, ← map_pow]
    congr 1
    apply Subtype.ext
    exact hx
  have htheta_surj : Function.Surjective (WittVector.fontaineTheta 𝓞_ℂ_[p] p) :=
    surjective_fontaineTheta hfrob
  intro q
  obtain ⟨⟨a, ⟨s, ⟨n, rfl⟩⟩⟩, hq⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers (p : 𝓞_ℂ_[p])) q
  obtain ⟨w, hw⟩ := htheta_surj a
  let pn : Submonoid.powers (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :=
    ⟨(p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ^ n, ⟨n, rfl⟩⟩
  refine ⟨IsLocalization.mk' (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))) w pn, ?_⟩
  have hmk := IsLocalization.mk'_spec'
    (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))) w pn
  have happ := congrArg (fontaineThetaInvertP 𝓞_ℂ_[p] p) hmk
  rw [map_mul] at happ
  have hmap_alg : ∀ x : WittVector p (PreTilt 𝓞_ℂ_[p] p),
      fontaineThetaInvertP 𝓞_ℂ_[p] p (algebraMap _ _ x) =
      algebraMap 𝓞_ℂ_[p] (Localization.Away (p : 𝓞_ℂ_[p]))
        (WittVector.fontaineTheta 𝓞_ℂ_[p] p x) := fun x => by
    simp [fontaineThetaInvertP]
  rw [hmap_alg, hmap_alg, hw, map_pow, map_natCast] at happ
  have hq_spec : algebraMap 𝓞_ℂ_[p] (Localization.Away (p : 𝓞_ℂ_[p])) ((p : 𝓞_ℂ_[p]) ^ n) * q =
      algebraMap 𝓞_ℂ_[p] (Localization.Away (p : 𝓞_ℂ_[p])) a := by
    let pO : Submonoid.powers (p : 𝓞_ℂ_[p]) := ⟨(p : 𝓞_ℂ_[p]) ^ n, ⟨n, rfl⟩⟩
    have hq' : IsLocalization.mk' (Localization.Away (p : 𝓞_ℂ_[p])) a pO = q := hq
    rw [← hq']
    exact IsLocalization.mk'_spec' (Localization.Away (p : 𝓞_ℂ_[p])) a pO
  have hunit : IsUnit (algebraMap 𝓞_ℂ_[p] (Localization.Away (p : 𝓞_ℂ_[p])) ((p : 𝓞_ℂ_[p]) ^ n)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (p : 𝓞_ℂ_[p])).pow n
  exact hunit.mul_right_inj.mp (happ.trans hq_spec.symm)

lemma bDeRhamPlus_algebraic_split (p : ℕ) [Fact p.Prime] :
    ∃ s : ℂ_[p] →+* BDeRhamPlus 𝓞_ℂ_[p] p,
      (thetaBDeRhamPlus p).comp s = RingHom.id ℂ_[p] := by
  let A := Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))
  let I : Ideal A := RingHom.ker (fontaineThetaInvertP 𝓞_ℂ_[p] p)
  let φ : A ⧸ I →+* ℂ_[p] :=
    Ideal.Quotient.lift I ((padicComplexOfLoc p).comp (fontaineThetaInvertP 𝓞_ℂ_[p] p))
      (fun x hx => by simp only [RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero])
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change padicComplexOfLoc p (fontaineThetaInvertP 𝓞_ℂ_[p] p a) = 0 at hz
      have h0 : fontaineThetaInvertP 𝓞_ℂ_[p] p a = 0 :=
        (padicComplexOfLoc_bijective p).1 (by simpa using hz)
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h0
    · intro z
      obtain ⟨q, rfl⟩ := (padicComplexOfLoc_bijective p).2 z
      obtain ⟨a, rfl⟩ := fontaineThetaInvertP_surjective p q
      exact ⟨Ideal.Quotient.mk I a, rfl⟩
  let eI : A ⧸ I ≃+* ℂ_[p] := RingEquiv.ofBijective φ hφ_bij
  exact exists_section_adicCompletion eI

lemma bDeRhamPlus_not_topological_split (p : ℕ) [Fact p.Prime] :
    ¬ ∃ s : ℂ_[p] →+* BDeRhamPlus 𝓞_ℂ_[p] p,
      @Continuous ℂ_[p] (BDeRhamPlus 𝓞_ℂ_[p] p) inferInstance
        (RingHom.ker (thetaBDeRhamPlus p)).adicTopology s ∧
      (thetaBDeRhamPlus p).comp s = RingHom.id ℂ_[p] := by
  rintro ⟨s, hcont, hsec⟩
  let J : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p) := RingHom.ker (thetaBDeRhamPlus p)
  have hp : p.Prime := Fact.out
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have htend0 : Filter.Tendsto (fun n : ℕ => (p : ℂ_[p]) ^ n) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun n : ℕ => ‖(p : ℂ_[p]) ^ n‖) = fun n => ((p : ℝ)⁻¹) ^ n := by
      funext n
      rw [norm_pow, padicComplex_norm_p]
    rw [hnorm]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt)
  let := J.adicTopology
  have hJ_nhds : (J : Set (BDeRhamPlus 𝓞_ℂ_[p] p)) ∈ nhds (0 : BDeRhamPlus 𝓞_ℂ_[p] p) := by
    have hmem := (J.hasBasis_nhds_zero_adic).mem_of_mem (i := 1) trivial
    simpa only [pow_one] using hmem
  have hs_tend : Filter.Tendsto (fun n : ℕ => s ((p : ℂ_[p]) ^ n)) Filter.atTop
      (nhds (0 : BDeRhamPlus 𝓞_ℂ_[p] p)) := by
    have h0 := hcont.tendsto 0
    rw [map_zero] at h0
    exact h0.comp htend0
  have hev : ∀ᶠ n : ℕ in Filter.atTop, s ((p : ℂ_[p]) ^ n) ∈ (J : Set (BDeRhamPlus 𝓞_ℂ_[p] p)) :=
    hs_tend hJ_nhds
  obtain ⟨n, hn⟩ := hev.exists
  have hzero : thetaBDeRhamPlus p (s ((p : ℂ_[p]) ^ n)) = 0 := hn
  have hid : thetaBDeRhamPlus p (s ((p : ℂ_[p]) ^ n)) = (p : ℂ_[p]) ^ n :=
    RingHom.congr_fun hsec ((p : ℂ_[p]) ^ n)
  rw [hid] at hzero
  exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero) hzero

end MO397653BDeRham

theorem OMA.solution : type_of% @OMA.S_mo_397653_c2.main := by
  intro p hp
  obtain ⟨h1, h2⟩ := MO397653Parent.parent_non_splitting p
  exact ⟨h1, h2, MO397653BDeRham.bDeRhamPlus_algebraic_split p,
    MO397653BDeRham.bDeRhamPlus_not_topological_split p⟩
