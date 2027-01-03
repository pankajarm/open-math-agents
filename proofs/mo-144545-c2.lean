import OMAStatements.S_mo_144545_c2
import Mathlib

/-!
# Proof for `mo-144545-c2`: Artinian local rings (general counterexample and char-0 residue field)

Credit: @pankajarm (corrected edition and proof of the characteristic-zero residue field case);
extending parent statement `mo-144545` (PR #78564, blob `65191598a4d8`) by `@marcusbuffett`,
first proof (PR #114029, blob `68c0b6d9b086`) by `@gertjanvdgoot`, and shorter proof on
upstream `main` (PR #125871, blob `2edeb821f8db`) by `@Oceanswave`.

Part 1 preserves `@Oceanswave`'s `ZMod 4` counterexample for the general statement.
Part 2 proves that every Artinian local ring `(R, 𝔪)` whose residue field `K = R / 𝔪` has
characteristic zero is a quotient of a truncated polynomial ring `k[x_1, …, x_n] / (x_i^N)`:
(1) `𝔪` is nilpotent (`𝔪^N = ⊥`) by the Artinian descending chain condition and Nakayama's
lemma; (2) a maximal subfield `A ≤ R` (constructed via Zorn's lemma starting from `ℚ ↪ R`)
surjects onto `K` (transcendental elements lift via `RatFunc A ↪ R`, algebraic elements lift
via Newton-Hensel iteration using `CharZero A` and `𝔪^N = ⊥`); (3) evaluating
`MvPolynomial (Fin n) A` at generators `u_1, …, u_n` of `𝔪` surjects onto `R` by descending
induction from `𝔪^N = ⊥`.
-/

namespace OMA_mo_144545_c2_Proof

/-! ## Part 1. Parent theorem verbatim (`ZMod 4` counterexample) -/

private theorem part1 :
    ¬ ∀ (R : Type) [CommRing R] [IsArtinianRing R] [IsLocalRing R],
      ∃ (k : Type) (_ : Field k) (n : ℕ) (a : Fin n → ℕ)
        (φ : (MvPolynomial (Fin n) k ⧸
          Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ a i)) →+* R),
        Function.Surjective φ := by
  intro H
  have : Fact (1 < 4) := ⟨by norm_num⟩
  have : IsLocalRing (ZMod 4) := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    have key : ∀ a : ZMod 4, (∃ b, a * b = 1) ∨ (∃ b, (1 - a) * b = 1) := by decide
    rcases key a with ⟨b, h⟩ | ⟨b, h⟩
    · exact Or.inl (IsUnit.of_mul_eq_one b h)
    · exact Or.inr (IsUnit.of_mul_eq_one b h)
  obtain ⟨k, hk, n, a, φ, -⟩ := H (ZMod 4)
  let ψ : k →+* ZMod 4 := φ.comp ((Ideal.Quotient.mk _).comp MvPolynomial.C)
  have : CharP k 4 := ψ.charP ψ.injective 4
  exact (by decide : ¬ Nat.Prime 4) (CharP.char_is_prime_of_two_le k 4 (by decide))

/-! ## Part 2. Characteristic-zero residue field case -/

private lemma maximalIdeal_pow_eq_bot (R : Type*) [CommRing R] [IsArtinianRing R] [IsLocalRing R] :
    ∃ N : ℕ, (IsLocalRing.maximalIdeal R) ^ N = ⊥ := by
  have hwf : WellFounded ((· < ·) : Ideal R → Ideal R → Prop) := wellFounded_lt
  obtain ⟨I, ⟨N, rfl⟩, hmin⟩ :=
    hwf.has_min (Set.range fun n : ℕ => (IsLocalRing.maximalIdeal R) ^ n) ⟨_, 0, rfl⟩
  have hle : (IsLocalRing.maximalIdeal R) ^ (N + 1) ≤ (IsLocalRing.maximalIdeal R) ^ N :=
    Ideal.pow_le_pow_right (Nat.le_succ N)
  have heq : (IsLocalRing.maximalIdeal R) ^ N = (IsLocalRing.maximalIdeal R) ^ (N + 1) := by
    by_contra hne
    have hlt : (IsLocalRing.maximalIdeal R) ^ (N + 1) < (IsLocalRing.maximalIdeal R) ^ N :=
      lt_of_le_of_ne hle (Ne.symm hne)
    exact hmin _ ⟨N + 1, rfl⟩ hlt
  have hsmul : (IsLocalRing.maximalIdeal R) ^ N ≤
      (IsLocalRing.maximalIdeal R) • (IsLocalRing.maximalIdeal R) ^ N := by
    rw [smul_eq_mul, ← pow_succ']
    exact le_of_eq heq
  have hfg : ((IsLocalRing.maximalIdeal R) ^ N).FG := IsNoetherian.noetherian _
  have hjac : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson (⊥ : Ideal R) := by
    rw [Ideal.jacobson]
    refine le_sInf fun J hJ => ?_
    exact le_of_eq (IsLocalRing.eq_maximalIdeal hJ.2).symm
  exact ⟨N, Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ hfg hsmul hjac⟩

private lemma taylor_first_order {R : Type*} [CommRing R] (p : Polynomial R) (r h : R) :
    ∃ q : R, p.eval (r + h) = p.eval r + (Polynomial.derivative p).eval r * h + h ^ 2 * q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    refine ⟨q₁ + q₂, ?_⟩
    simp only [Polynomial.eval_add, map_add, hq₁, hq₂]
    ring
  | monomial m c =>
    have hpow : ∀ n : ℕ, ∃ q : R, (r + h) ^ n = r ^ n + (n : R) * r ^ (n - 1) * h + h ^ 2 * q := by
      intro n
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨q, hq⟩ := ih
        cases n with
        | zero => exact ⟨0, by simp⟩
        | succ n =>
          refine ⟨q * (r + h) + ((n + 1 : ℕ) : R) * r ^ n, ?_⟩
          have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
          rw [hsub] at hq
          rw [pow_succ, hq]
          push_cast
          ring
    obtain ⟨q, hq⟩ := hpow m
    refine ⟨c * q, ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    rw [hq]
    ring

private lemma newton_lift {R : Type*} [CommRing R] [IsLocalRing R]
    {N : ℕ} (hN : (IsLocalRing.maximalIdeal R) ^ N = ⊥)
    (p : Polynomial R) (r₀ : R)
    (hr₀ : p.eval r₀ ∈ IsLocalRing.maximalIdeal R)
    (hderiv : IsUnit ((Polynomial.derivative p).eval r₀)) :
    ∃ r : R, r - r₀ ∈ IsLocalRing.maximalIdeal R ∧ p.eval r = 0 := by
  have hstep : ∀ k : ℕ, ∃ r : R, r - r₀ ∈ IsLocalRing.maximalIdeal R ∧
      p.eval r ∈ (IsLocalRing.maximalIdeal R) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨r₀, by simp, ?_⟩
      simpa using hr₀
    | succ k ih =>
      obtain ⟨r, hr_sub, hr_val⟩ := ih
      have hres_eq : IsLocalRing.residue R r = IsLocalRing.residue R r₀ := by
        rw [← sub_eq_zero, ← map_sub]
        exact (IsLocalRing.residue_eq_zero_iff _).mpr hr_sub
      have hderiv_res : IsLocalRing.residue R ((Polynomial.derivative p).eval r) =
          IsLocalRing.residue R ((Polynomial.derivative p).eval r₀) := by
        simp only [Polynomial.eval, Polynomial.hom_eval₂, hres_eq]
      have hderiv_unit : IsUnit ((Polynomial.derivative p).eval r) := by
        by_contra hnu
        have hmem : (Polynomial.derivative p).eval r ∈ IsLocalRing.maximalIdeal R :=
          (IsLocalRing.mem_maximalIdeal _).mpr hnu
        have h0 : IsLocalRing.residue R ((Polynomial.derivative p).eval r) = 0 :=
          (IsLocalRing.residue_eq_zero_iff _).mpr hmem
        rw [hderiv_res] at h0
        have hmem0 : (Polynomial.derivative p).eval r₀ ∈ IsLocalRing.maximalIdeal R :=
          (IsLocalRing.residue_eq_zero_iff _).mp h0
        exact ((IsLocalRing.mem_maximalIdeal _).mp hmem0) hderiv
      obtain ⟨u, hu⟩ := hderiv_unit
      let h : R := -p.eval r * (u⁻¹ : Rˣ)
      have hh_mem : h ∈ (IsLocalRing.maximalIdeal R) ^ (k + 1) := by
        dsimp only [h]
        rw [neg_mul]
        exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hr_val)
      have hh_max : h ∈ IsLocalRing.maximalIdeal R :=
        Ideal.pow_le_self (Nat.succ_ne_zero k) hh_mem
      obtain ⟨q, hq⟩ := taylor_first_order p r h
      refine ⟨r + h, ?_, ?_⟩
      · have : r + h - r₀ = (r - r₀) + h := by ring
        rw [this]
        exact Ideal.add_mem _ hr_sub hh_max
      · have hcancel : p.eval r + (Polynomial.derivative p).eval r * h = 0 := by
          dsimp only [h]
          rw [← hu]
          have : (u : R) * (-p.eval r * (u⁻¹ : Rˣ)) = -p.eval r * ((u : R) * (u⁻¹ : Rˣ)) := by ring
          rw [this, Units.mul_inv, mul_one, add_neg_cancel]
        rw [hq, hcancel, zero_add]
        have hh2 : h ^ 2 ∈ (IsLocalRing.maximalIdeal R) ^ (k + 2) := by
          have hmul : h * h ∈ (IsLocalRing.maximalIdeal R) ^ (k + 1) *
              (IsLocalRing.maximalIdeal R) ^ (k + 1) := Ideal.mul_mem_mul hh_mem hh_mem
          rw [← pow_two h, ← pow_add] at hmul
          exact Ideal.pow_le_pow_right (by omega) hmul
        exact Ideal.mul_mem_right q _ hh2
  obtain ⟨r, hr_sub, hr_val⟩ := hstep N
  have hbot : p.eval r ∈ (⊥ : Ideal R) := by
    rw [← hN]
    exact Ideal.pow_le_pow_right (Nat.le_succ N) hr_val
  exact ⟨r, hr_sub, Ideal.mem_bot.mp hbot⟩

private lemma exists_coeff_field (R : Type*) [CommRing R] [IsArtinianRing R] [IsLocalRing R]
    [CharZero (IsLocalRing.ResidueField R)] :
    ∃ σ : IsLocalRing.ResidueField R →+* R,
      ∀ α : IsLocalRing.ResidueField R, IsLocalRing.residue R (σ α) = α := by
  classical
  obtain ⟨N, hN⟩ := maximalIdeal_pow_eq_bot R
  let S : Set (Subring R) := {A : Subring R | ∀ a ∈ A, a ≠ 0 → ∃ b ∈ A, a * b = 1}
  -- Base element (image of ℚ →+* R)
  have hrat_unit : ∀ y : nonZeroDivisors ℤ, IsUnit (Int.castRingHom R y.1) := by
    rintro ⟨z, hz⟩
    have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
    have hres : IsLocalRing.residue R (z : R) ≠ 0 := by
      rw [map_intCast]
      exact Int.cast_ne_zero.mpr hz0
    by_contra hnu
    exact hres ((IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
  let qHom : ℚ →+* R := IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Int.castRingHom R) hrat_unit
  have hA0 : qHom.range ∈ S := by
    intro a ha ha0
    rcases ha with ⟨q, rfl⟩
    have hq0 : q ≠ 0 := by intro h; apply ha0; rw [h, map_zero]
    exact ⟨qHom q⁻¹, ⟨q⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel₀ hq0, map_one]⟩
  -- Zorn's lemma on S
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ A ∈ c, A ≤ ub := by
    intro c hcS hch
    by_cases hne : c.Nonempty
    · refine ⟨sSup c, ?_, fun A hA => le_sSup hA⟩
      have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
      intro a ha ha0
      have hmem : a ∈ ⋃ A ∈ c, (A : Set R) := by
        rwa [← Subring.coe_sSup_of_directedOn hne hdir]
      rcases Set.mem_iUnion₂.mp hmem with ⟨A, hAc, haA⟩
      obtain ⟨b, hbA, hab⟩ := hcS hAc a haA ha0
      exact ⟨b, le_sSup hAc hbA, hab⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨qHom.range, hA0, fun _ h => False.elim h⟩
  obtain ⟨A, _, hA_max⟩ :=
    zorn_le_nonempty₀ S (fun c hc hch _ _ => hchain c hc hch) qHom.range hA0
  have hA_mem : A ∈ S := hA_max.prop
  let fieldA : Field A :=
    { inv := fun x =>
        if hx : x = 0 then 0
        else ⟨Classical.choose (hA_mem x.1 x.2 (fun h => hx (Subtype.ext h))),
          (Classical.choose_spec (hA_mem x.1 x.2 (fun h => hx (Subtype.ext h)))).1⟩
      exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
      mul_inv_cancel := fun x hx => by
        simp only [dif_neg hx]
        apply Subtype.ext
        exact (Classical.choose_spec (hA_mem x.1 x.2 (fun h => hx (Subtype.ext h)))).2
      inv_zero := by simp
      nnqsmul := _
      qsmul := _ }
  let πA : A →+* IsLocalRing.ResidueField R := (IsLocalRing.residue R).comp A.subtype
  have hA_surj : ∀ α : IsLocalRing.ResidueField R, ∃ a ∈ A, IsLocalRing.residue R a = α := by
    intro α
    by_contra hnot
    have hcharA : CharZero A := by
      refine ⟨fun m n hmn => ?_⟩
      have h1 := congrArg πA hmn
      simp only [map_natCast] at h1
      exact Nat.cast_injective h1
    let _ : Algebra A (IsLocalRing.ResidueField R) := πA.toAlgebra
    by_cases halg : IsAlgebraic A α
    · -- Case 2 (α is algebraic over A; lift root of minpoly A α via Newton-Hensel)
      have hint : IsIntegral A α := halg.isIntegral
      let p : Polynomial A := minpoly A α
      have hp_monic : p.Monic := minpoly.monic hint
      have hp_irred : Irreducible p := minpoly.irreducible hint
      have hp_deg_pos : 0 < p.natDegree := minpoly.natDegree_pos hint
      have hp_deriv_ne : Polynomial.derivative p ≠ 0 := by
        intro h0
        have hlc : (Polynomial.derivative p).coeff (p.natDegree - 1) =
            (p.natDegree : A) * p.coeff p.natDegree := by
          rw [Polynomial.coeff_derivative]
          have hsub : p.natDegree - 1 + 1 = p.natDegree := Nat.sub_add_cancel hp_deg_pos
          rw [hsub, mul_comm]
          congr 1
          exact_mod_cast hsub
        rw [h0, Polynomial.coeff_zero, hp_monic.coeff_natDegree, mul_one] at hlc
        exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_deg_pos)) hlc.symm
      have hp_deriv_deg : (Polynomial.derivative p).degree < p.degree :=
        Polynomial.degree_derivative_lt hp_monic.ne_zero
      have hderiv_aeval_ne : Polynomial.aeval α (Polynomial.derivative p) ≠ 0 :=
        fun h0 => not_le_of_gt hp_deriv_deg (minpoly.degree_le_of_ne_zero A α hp_deriv_ne h0)
      obtain ⟨r₀, hr₀⟩ := IsLocalRing.residue_surjective α
      let pR : Polynomial R := p.map A.subtype
      have hpR_eval : pR.eval r₀ ∈ IsLocalRing.maximalIdeal R := by
        rw [← IsLocalRing.residue_eq_zero_iff]
        have h1 : IsLocalRing.residue R (pR.eval r₀) = Polynomial.aeval α p := by
          dsimp only [pR]
          rw [Polynomial.eval_map, Polynomial.hom_eval₂, hr₀]
          rfl
        rw [h1]
        exact minpoly.aeval A α
      have hpR_deriv_unit : IsUnit ((Polynomial.derivative pR).eval r₀) := by
        by_contra hnu
        have h0 : IsLocalRing.residue R ((Polynomial.derivative pR).eval r₀) = 0 :=
          (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        have h1 : IsLocalRing.residue R ((Polynomial.derivative pR).eval r₀) =
            Polynomial.aeval α (Polynomial.derivative p) := by
          dsimp only [pR]
          rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.hom_eval₂, hr₀]
          rfl
        rw [h1] at h0
        exact hderiv_aeval_ne h0
      obtain ⟨r, hr_sub, hr_root⟩ := newton_lift hN pR r₀ hpR_eval hpR_deriv_unit
      have hr_res : IsLocalRing.residue R r = α := by
        rw [← hr₀, ← sub_eq_zero, ← map_sub]
        exact (IsLocalRing.residue_eq_zero_iff _).mpr hr_sub
      let ev : Polynomial A →+* R := Polynomial.eval₂RingHom A.subtype r
      have hker_le : Ideal.span ({p} : Set (Polynomial A)) ≤ RingHom.ker ev := by
        rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        show Polynomial.eval₂ A.subtype r p = 0
        rw [← Polynomial.eval_map]
        exact hr_root
      have hmax_p : (Ideal.span ({p} : Set (Polynomial A))).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hp_irred
      have hker_ne_top : RingHom.ker ev ≠ ⊤ := by
        intro htop
        have h1 : (1 : Polynomial A) ∈ RingHom.ker ev := by rw [htop]; trivial
        rw [RingHom.mem_ker, map_one] at h1
        exact one_ne_zero h1
      have hker_eq : RingHom.ker ev = Ideal.span ({p} : Set (Polynomial A)) :=
        (hmax_p.eq_of_le hker_ne_top hker_le).symm
      have hA'_mem : ev.range ∈ S := by
        intro a ha ha0
        rcases ha with ⟨q, rfl⟩
        have hq_not_ker : q ∉ Ideal.span ({p} : Set (Polynomial A)) := by
          rw [← hker_eq, RingHom.mem_ker]; exact ha0
        obtain ⟨s, i, hi, hsi⟩ := hmax_p.exists_inv hq_not_ker
        have hi0 : ev i = 0 := RingHom.mem_ker.mp (hker_le hi)
        have hmul : ev q * ev s = 1 := by
          have h1 := congrArg ev hsi
          rw [map_add, map_mul, map_one, hi0, add_zero, mul_comm] at h1
          exact h1
        exact ⟨ev s, ⟨s, rfl⟩, hmul⟩
      have hA_le : A ≤ ev.range := by
        intro a ha
        exact ⟨Polynomial.C ⟨a, ha⟩, by simp [ev]⟩
      have hA_eq : A = ev.range := hA_max.eq_of_le hA'_mem hA_le
      have hr_in_A : r ∈ A := by
        rw [hA_eq]; exact ⟨Polynomial.X, by simp [ev]⟩
      exact hnot ⟨r, hr_in_A, hr_res⟩
    · -- Case 1 (α is transcendental over A; lift via RatFunc A →+* R)
      obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective α
      let ev : Polynomial A →+* R := Polynomial.eval₂RingHom A.subtype r
      have hev_unit : ∀ y : nonZeroDivisors (Polynomial A), IsUnit (ev y.1) := by
        rintro ⟨q, hq⟩
        have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
        have hres_ne : IsLocalRing.residue R (ev q) ≠ 0 := by
          intro h0
          apply halg
          refine ⟨q, hq0, ?_⟩
          have h1 : IsLocalRing.residue R (ev q) = Polynomial.aeval α q := by
            dsimp only [ev]
            rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, hr]
            rfl
          rw [← h1]
          exact h0
        by_contra hnu
        exact hres_ne ((IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
      let rfHom : RatFunc A →+* R :=
        IsLocalization.lift (M := nonZeroDivisors (Polynomial A)) (g := ev) hev_unit
      have hA'_mem : rfHom.range ∈ S := by
        intro a ha ha0
        rcases ha with ⟨f, rfl⟩
        have hf0 : f ≠ 0 := by intro h; apply ha0; rw [h, map_zero]
        exact ⟨rfHom f⁻¹, ⟨f⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel₀ hf0, map_one]⟩
      have hA_le : A ≤ rfHom.range := by
        intro a ha
        refine ⟨RatFunc.C ⟨a, ha⟩, ?_⟩
        change rfHom (algebraMap (Polynomial A) (RatFunc A) (Polynomial.C ⟨a, ha⟩)) = a
        rw [IsLocalization.lift_eq]
        simp [ev]
      have hA_eq : A = rfHom.range := hA_max.eq_of_le hA'_mem hA_le
      have hr_in_A : r ∈ A := by
        rw [hA_eq]
        refine ⟨RatFunc.X, ?_⟩
        change rfHom (algebraMap (Polynomial A) (RatFunc A) Polynomial.X) = r
        rw [IsLocalization.lift_eq]
        simp [ev]
      exact hnot ⟨r, hr_in_A, hr⟩
  have hπA_bij : Function.Bijective πA :=
    ⟨πA.injective, fun α => by
      obtain ⟨a, haA, ha⟩ := hA_surj α
      exact ⟨⟨a, haA⟩, ha⟩⟩
  let eK : A ≃+* IsLocalRing.ResidueField R := RingEquiv.ofBijective πA hπA_bij
  refine ⟨A.subtype.comp eK.symm.toRingHom, fun α => ?_⟩
  change πA (eK.symm α) = α
  exact eK.apply_symm_apply α

private theorem part2 :
    ∀ (R : Type) [CommRing R] [IsArtinianRing R] [IsLocalRing R]
      [CharZero (IsLocalRing.ResidueField R)],
      ∃ (k : Type) (_ : Field k) (n : ℕ) (a : Fin n → ℕ)
        (φ : (MvPolynomial (Fin n) k ⧸
          Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ a i)) →+* R),
        Function.Surjective φ := by
  intro R _ _ _ _
  obtain ⟨N, hN⟩ := maximalIdeal_pow_eq_bot R
  obtain ⟨σ, hσ_sec⟩ := exists_coeff_field R
  have hfg : (IsLocalRing.maximalIdeal R).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs⟩ := hfg
  let n : ℕ := s.card
  let e : Fin n ≃ s := s.equivFin.symm
  let u : Fin n → R := fun i => (e i).1
  have hu_span : Ideal.span (Set.range u) = IsLocalRing.maximalIdeal R := by
    rw [← hs]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe, u]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  have hu_mem : ∀ i : Fin n, u i ∈ IsLocalRing.maximalIdeal R := fun i => by
    rw [← hu_span]; exact Ideal.subset_span ⟨i, rfl⟩
  let ψ : MvPolynomial (Fin n) (IsLocalRing.ResidueField R) →+* R := MvPolynomial.eval₂Hom σ u
  let I : Ideal (MvPolynomial (Fin n) (IsLocalRing.ResidueField R)) :=
    Ideal.span (Set.range fun i =>
      (MvPolynomial.X i : MvPolynomial (Fin n) (IsLocalRing.ResidueField R)) ^ N)
  have hI_le : I ≤ RingHom.ker ψ := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_pow]
    have h1 : ψ (MvPolynomial.X i) = u i := MvPolynomial.eval₂Hom_X' _ _ _
    rw [h1]
    have hpow : u i ^ N ∈ (IsLocalRing.maximalIdeal R) ^ N := Ideal.pow_mem_pow (hu_mem i) N
    rw [hN] at hpow
    exact Ideal.mem_bot.mp hpow
  let φ : (MvPolynomial (Fin n) (IsLocalRing.ResidueField R) ⧸ I) →+* R :=
    Ideal.Quotient.lift I ψ hI_le
  refine ⟨IsLocalRing.ResidueField R, inferInstance, n, fun _ => N, φ, ?_⟩
  -- Prove ψ is surjective (hence φ is surjective)
  have hstep : ∀ k : ℕ, ∀ x ∈ (IsLocalRing.maximalIdeal R) ^ k,
      ∃ y ∈ ψ.range, y ∈ (IsLocalRing.maximalIdeal R) ^ k ∧
        x - y ∈ (IsLocalRing.maximalIdeal R) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro x _
      let α := IsLocalRing.residue R x
      refine ⟨σ α, ⟨MvPolynomial.C α, by simp [ψ]⟩, by simp, ?_⟩
      rw [pow_one, ← IsLocalRing.residue_eq_zero_iff, map_sub, hσ_sec, sub_self]
    | succ k ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro s hs t ht
        obtain ⟨y, hy_rng, hy_pow, hsy⟩ := ih s hs
        rw [← hu_span, Ideal.mem_span_range_iff_exists_fun] at ht
        obtain ⟨r, rfl⟩ := ht
        let a : Fin n → IsLocalRing.ResidueField R := fun i => IsLocalRing.residue R (r i)
        have ha : ∀ i : Fin n, r i - σ (a i) ∈ IsLocalRing.maximalIdeal R := fun i =>
          (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, hσ_sec, sub_self])
        let z : R := ∑ i : Fin n, σ (a i) * u i
        have hz_rng : z ∈ ψ.range := by
          refine ⟨∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i, ?_⟩
          simp [ψ, z, map_sum, map_mul]
        have hz_max : z ∈ IsLocalRing.maximalIdeal R :=
          Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hu_mem i)
        have htz : (∑ i : Fin n, r i * u i) - z ∈ (IsLocalRing.maximalIdeal R) ^ 2 := by
          have heq : (∑ i : Fin n, r i * u i) - z = ∑ i : Fin n, (r i - σ (a i)) * u i := by
            dsimp only [z]; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [heq, pow_two]
          exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (ha i) (hu_mem i)
        refine ⟨y * z, mul_mem hy_rng hz_rng, by rw [pow_succ]; exact Ideal.mul_mem_mul hy_pow hz_max, ?_⟩
        have hdiff : s * (∑ i : Fin n, r i * u i) - y * z =
            (s - y) * (∑ i : Fin n, r i * u i) + y * ((∑ i : Fin n, r i * u i) - z) := by ring
        rw [hdiff]
        have ht_max : (∑ i : Fin n, r i * u i) ∈ IsLocalRing.maximalIdeal R :=
          Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hu_mem i)
        have h1 : (s - y) * (∑ i : Fin n, r i * u i) ∈ (IsLocalRing.maximalIdeal R) ^ (k + 2) := by
          rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
          exact Ideal.mul_mem_mul hsy ht_max
        have h2 : y * ((∑ i : Fin n, r i * u i) - z) ∈ (IsLocalRing.maximalIdeal R) ^ (k + 2) := by
          rw [show k + 2 = k + 2 from rfl, pow_add]
          exact Ideal.mul_mem_mul hy_pow htz
        exact Ideal.add_mem _ h1 h2
      · intro x₁ x₂ ⟨y₁, hy₁_rng, hy₁_pow, hx₁⟩ ⟨y₂, hy₂_rng, hy₂_pow, hx₂⟩
        refine ⟨y₁ + y₂, add_mem hy₁_rng hy₂_rng, Ideal.add_mem _ hy₁_pow hy₂_pow, ?_⟩
        have : x₁ + x₂ - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := by ring
        rw [this]
        exact Ideal.add_mem _ hx₁ hx₂
  have hdesc : ∀ d : ℕ, ∀ x ∈ (IsLocalRing.maximalIdeal R) ^ (N - d), x ∈ ψ.range := by
    intro d
    induction d with
    | zero =>
      intro x hx
      rw [Nat.sub_zero, hN] at hx
      rw [Ideal.mem_bot.mp hx]
      exact zero_mem ψ.range
    | succ d ih =>
      intro x hx
      by_cases hd : d < N
      · obtain ⟨y, hy_rng, _, hxy⟩ := hstep (N - (d + 1)) x hx
        have hidx : N - (d + 1) + 1 = N - d := by omega
        rw [hidx] at hxy
        have hxy_rng : x - y ∈ ψ.range := ih (x - y) hxy
        have : x = (x - y) + y := by ring
        rw [this]
        exact add_mem hxy_rng hy_rng
      · have hidx : N - (d + 1) = N - d := by omega
        rw [hidx] at hx
        exact ih x hx
  intro x
  have hx_rng : x ∈ ψ.range := by
    have hx0 : x ∈ (IsLocalRing.maximalIdeal R) ^ (N - N) := by simp
    exact hdesc N x hx0
  rcases hx_rng with ⟨p, rfl⟩
  exact ⟨Ideal.Quotient.mk I p, rfl⟩

end OMA_mo_144545_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_144545_c2.main :=
  ⟨OMA_mo_144545_c2_Proof.part1, OMA_mo_144545_c2_Proof.part2⟩
