import OMAStatements.S_mo_88524_c2

namespace OMA.S_mo_88524_c2.Proof

open Polynomial

/-! ### Part (i): Parent statement (Aschenbrenner's example) -/

private theorem part1_parent :
    ∀ p d : ℕ, 1 < p → 1 < d →
      ((1 - C (p : ℤ) * X) * (∑ i ∈ Finset.range d, C ((p : ℤ) ^ i) * X ^ i) +
          C ((p : ℤ) ^ d) * X * X ^ (d - 1) = 1) ∧
      ∀ U V : ℤ[X], (1 - C (p : ℤ) * X) * U + C ((p : ℤ) ^ d) * X * V = 1 →
        d - 1 ≤ U.natDegree ∧ d - 1 ≤ V.natDegree := by
  intro p d hp hd
  refine ⟨?_, ?_⟩
  · have hs : ∑ i ∈ Finset.range d, C ((p : ℤ) ^ i) * X ^ i
        = ∑ i ∈ Finset.range d, (C (p : ℤ) * X) ^ i :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, C_pow]
    rw [hs, mul_neg_geom_sum, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d),
      mul_pow, C_pow]
    ring
  · intro U V h
    simp only [sub_mul, one_mul, mul_assoc] at h
    have key : ∀ n, U.coeff (n + 1) - (p : ℤ) * U.coeff n + (p : ℤ) ^ d * V.coeff n = 0 := by
      intro n
      have h1 := congrArg (fun P => coeff P (n + 1)) h
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul] at h1
      have h2 : (1 : ℤ[X]).coeff (n + 1) = 0 := by
        rw [coeff_one]
        simp
      rw [h2] at h1
      linear_combination h1
    have h0 : U.coeff 0 = 1 := by
      have h1 := congrArg (fun P => coeff P 0) h
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_zero, coeff_one_zero] at h1
      linear_combination h1
    have hind : ∀ n, (p : ℤ) ^ d ∣ U.coeff n - (p : ℤ) ^ n := by
      intro n
      induction n with
      | zero => rw [h0, pow_zero, sub_self]; exact dvd_zero _
      | succ n ih =>
        obtain ⟨c, hc⟩ := ih
        exact ⟨(p : ℤ) * c - V.coeff n, by linear_combination key n + (p : ℤ) * hc⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hU : d - 1 ≤ U.natDegree := by
      by_contra hlt
      have hc : U.coeff (d - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h3 := hind (d - 1)
      rw [hc, zero_sub, dvd_neg] at h3
      have h4 : p ^ d ∣ p ^ (d - 1) := by exact_mod_cast h3
      rw [Nat.pow_dvd_pow_iff_le_right hp] at h4
      omega
    refine ⟨hU, ?_⟩
    have hU0 : U ≠ 0 := by
      intro hz
      rw [hz, coeff_zero] at h0
      exact zero_ne_one h0
    have hlead : U.coeff U.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hU0
    have hV : V.coeff U.natDegree ≠ 0 := by
      intro hv
      have h5 := key U.natDegree
      rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), hv, mul_zero, add_zero,
        zero_sub, neg_eq_zero] at h5
      exact hlead ((mul_eq_zero.1 h5).resolve_left hp0)
    exact hU.trans (le_natDegree_of_ne_zero hV)

/-! ### Part (ii): No degree-only bound exists over `ℤ[X]` -/

private theorem part2_no_deg_only_bound :
    ¬ ∃ f : ℕ → ℕ → ℕ, ∀ A B : ℤ[X],
      (∃ U V : ℤ[X], A * U + B * V = 1) →
      ∃ U V : ℤ[X], A * U + B * V = 1 ∧
        U.natDegree ≤ f A.natDegree B.natDegree ∧
        V.natDegree ≤ f A.natDegree B.natDegree := by
  rintro ⟨f, hf⟩
  let d : ℕ := f 1 1 + 2
  have hd : 1 < d := by omega
  let A : ℤ[X] := 1 - C (2 : ℤ) * X
  let B : ℤ[X] := C ((2 : ℤ) ^ d) * X
  have hAdeg : A.natDegree = 1 := by
    have hA' : A = C (-2 : ℤ) * X + C (1 : ℤ) := by
      simp only [A, map_neg, map_ofNat, map_one]
      ring
    have hdeg1 : (C (-2 : ℤ) * X).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul (by norm_num), natDegree_X]
    rw [hA', Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg1, natDegree_C]; norm_num),
      hdeg1]
  have hBdeg : B.natDegree = 1 := by
    simp only [B, Polynomial.natDegree_C_mul (by positivity : ((2 : ℤ) ^ d) ≠ 0), natDegree_X]
  have hgen := part1_parent 2 d (by norm_num) hd
  obtain ⟨U, V, hUV, hUdeg, _⟩ := hf A B ⟨_, _, hgen.1⟩
  have hlb := (hgen.2 U V hUV).1
  rw [hAdeg, hBdeg] at hUdeg
  omega

/-! ### Part (iii): Sharp effective bound via Sylvester resultant and prime-power lifting -/

private lemma resultant_ne_zero_of_bezout {A B U₀ V₀ : ℤ[X]} (h : A * U₀ + B * V₀ = 1) :
    A.resultant B ≠ 0 := by
  by_cases h0 : A.natDegree = 0 ∧ B.natDegree = 0
  · rw [Polynomial.resultant, h0.1, h0.2]
    simp
  · have hA_ne : A ≠ 0 := by
      intro hA0
      rw [hA0, zero_mul, zero_add] at h
      have hBunit : IsUnit B := isUnit_iff_exists_inv.mpr ⟨V₀, h⟩
      have hBdeg : B.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hBunit
      rw [hA0, natDegree_zero] at h0
      exact h0 ⟨rfl, hBdeg⟩
    have hB_ne : B ≠ 0 := by
      intro hB0
      rw [hB0, zero_mul, add_zero] at h
      have hAunit : IsUnit A := isUnit_iff_exists_inv.mpr ⟨U₀, h⟩
      have hAdeg : A.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hAunit
      rw [hB0, natDegree_zero] at h0
      exact h0 ⟨hAdeg, rfl⟩
    let φ : ℤ →+* ℚ := Int.castRingHom ℚ
    have hφ : Function.Injective φ := Int.cast_injective
    have hmap_cop : IsCoprime (A.map φ) (B.map φ) := by
      refine ⟨U₀.map φ, V₀.map φ, ?_⟩
      rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add,
        mul_comm U₀ A, mul_comm V₀ B, h, Polynomial.map_one]
    have hres_map : φ (A.resultant B) = (A.map φ).resultant (B.map φ) := by
      have h1 := Polynomial.resultant_map_map A B A.natDegree B.natDegree φ
      rw [← h1, Polynomial.natDegree_map_eq_of_injective hφ,
        Polynomial.natDegree_map_eq_of_injective hφ]
    intro hzero
    rw [hzero, map_zero] at hres_map
    have hiff := Polynomial.resultant_eq_zero_iff (f := A.map φ) (g := B.map φ)
    exact (hiff.mp hres_map.symm).2 hmap_cop

private lemma lift_zmod_poly (p : ℕ) [NeZero p] (P : (ZMod p)[X]) :
    ∃ Q : ℤ[X], Q.map (Int.castRingHom (ZMod p)) = P ∧ Q.natDegree ≤ P.natDegree := by
  let Q : ℤ[X] := ∑ i ∈ Finset.range (P.natDegree + 1), C (ZMod.val (P.coeff i) : ℤ) * X ^ i
  refine ⟨Q, ?_, ?_⟩
  · ext k
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · change ((ZMod.val (P.coeff k) : ℤ) : ZMod p) = P.coeff k
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun i hi => ?_
    rw [Finset.mem_range] at hi
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    omega

private lemma mod_prime_bezout {A B U₀ V₀ : ℤ[X]} (h : A * U₀ + B * V₀ = 1)
    {p : ℕ} (hp : Nat.Prime p) :
    ∃ u₁ v₁ : ℤ[X],
      (∀ i : ℕ, (p : ℤ) ∣ (A * u₁ + B * v₁ - 1).coeff i) ∧
      u₁.natDegree ≤ B.natDegree - 1 ∧
      v₁.natDegree ≤ A.natDegree - 1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let A' := A.map φ
  let B' := B.map φ
  let U' := U₀.map φ
  let V' := V₀.map φ
  have hAB' : A' * U' + B' * V' = 1 := by
    simp only [A', B', U', V', ← Polynomial.map_mul, ← Polynomial.map_add, h, Polynomial.map_one]
  have hA'deg : A'.natDegree ≤ A.natDegree := Polynomial.natDegree_map_le
  have hB'deg : B'.natDegree ≤ B.natDegree := Polynomial.natDegree_map_le
  have hex_mod : ∃ u' v' : (ZMod p)[X], A' * u' + B' * v' = 1 ∧
      u'.natDegree ≤ B.natDegree - 1 ∧ v'.natDegree ≤ A.natDegree - 1 := by
    by_cases hB'0 : B' = 0
    · rw [hB'0, zero_mul, add_zero] at hAB'
      have hA'deg0 : A'.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨U', hAB'⟩)
      have hA'C : A' = C (A'.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hA'deg0
      have h0 : A'.coeff 0 * U'.coeff 0 = 1 := by
        have := congrArg (fun P => P.coeff 0) hAB'
        simpa [Polynomial.mul_coeff_zero] using this
      refine ⟨C (U'.coeff 0), 0, ?_, by simp, by simp⟩
      rw [hA'C, mul_zero, add_zero, ← C_mul, h0, map_one]
    · by_cases hA'0 : A' = 0
      · rw [hA'0, zero_mul, zero_add] at hAB'
        have hB'deg0 : B'.natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨V', hAB'⟩)
        have hB'C : B' = C (B'.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB'deg0
        have h0 : B'.coeff 0 * V'.coeff 0 = 1 := by
          have := congrArg (fun P => P.coeff 0) hAB'
          simpa [Polynomial.mul_coeff_zero] using this
        refine ⟨0, C (V'.coeff 0), ?_, by simp, by simp⟩
        rw [hB'C, mul_zero, zero_add, ← C_mul, h0, map_one]
      · let q' := U' / B'
        let u' := U' % B'
        let v' := V' + A' * q'
        have hdiv : B' * q' + u' = U' := EuclideanDomain.div_add_mod U' B'
        have hbez : A' * u' + B' * v' = 1 := by
          calc A' * u' + B' * v'
              = A' * (B' * q' + u') + B' * V' := by simp only [v']; ring
            _ = A' * U' + B' * V' := by rw [hdiv]
            _ = 1 := hAB'
        have hu'_deg_lt : u'.degree < B'.degree := Polynomial.degree_mod_lt U' hB'0
        have hu'_natDeg : u'.natDegree ≤ B.natDegree - 1 := by
          by_cases hu'0 : u' = 0
          · simp [hu'0]
          · have hlt : u'.natDegree < B'.natDegree := by
              rw [Polynomial.degree_eq_natDegree hu'0, Polynomial.degree_eq_natDegree hB'0]
                at hu'_deg_lt
              exact WithBot.coe_lt_coe.mp hu'_deg_lt
            omega
        have hv'_natDeg : v'.natDegree ≤ A.natDegree - 1 := by
          by_cases hv'0 : v' = 0
          · simp [hv'0]
          · have hBv' : B' * v' = 1 - A' * u' := eq_sub_of_add_eq' hbez
            have hdeg_lhs : (B' * v').natDegree = B'.natDegree + v'.natDegree :=
              Polynomial.natDegree_mul hB'0 hv'0
            by_cases hu'0 : u' = 0
            · rw [hu'0, mul_zero, sub_zero] at hBv'
              rw [hBv', natDegree_one] at hdeg_lhs
              omega
            · have hlt_u : u'.natDegree < B'.natDegree := by
                rw [Polynomial.degree_eq_natDegree hu'0, Polynomial.degree_eq_natDegree hB'0]
                  at hu'_deg_lt
                exact WithBot.coe_lt_coe.mp hu'_deg_lt
              have hdeg_rhs : (1 - A' * u').natDegree ≤ A'.natDegree + u'.natDegree := by
                refine (Polynomial.natDegree_sub_le _ _).trans ?_
                rw [natDegree_one]
                exact max_le (Nat.zero_le _) Polynomial.natDegree_mul_le
              rw [hBv'] at hdeg_lhs
              omega
        exact ⟨u', v', hbez, hu'_natDeg, hv'_natDeg⟩
  obtain ⟨u', v', hbez', hu'deg, hv'deg⟩ := hex_mod
  obtain ⟨u₁, hu₁_map, hu₁_deg⟩ := lift_zmod_poly p u'
  obtain ⟨v₁, hv₁_map, hv₁_deg⟩ := lift_zmod_poly p v'
  refine ⟨u₁, v₁, ?_, hu₁_deg.trans hu'deg, hv₁_deg.trans hv'deg⟩
  intro i
  have hmap_zero : (A * u₁ + B * v₁ - 1).map φ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_one]
    change A' * u₁.map (Int.castRingHom (ZMod p)) + B' * v₁.map (Int.castRingHom (ZMod p)) - 1 = 0
    rw [hu₁_map, hv₁_map, hbez', sub_self]
  have hci : φ ((A * u₁ + B * v₁ - 1).coeff i) = 0 := by
    rw [← Polynomial.coeff_map, hmap_zero, coeff_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hci

private lemma bezout_step_bound {A B u v : ℤ[X]}
    (hu : u.natDegree ≤ B.natDegree - 1) (hv : v.natDegree ≤ A.natDegree - 1) :
    (A * u + B * v - 1).natDegree ≤ bezoutStep A.natDegree B.natDegree := by
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  rw [natDegree_one]
  refine max_le ?_ (Nat.zero_le _)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans ?_
    unfold bezoutStep
    split_ifs with h <;> omega
  · refine Polynomial.natDegree_mul_le.trans ?_
    unfold bezoutStep
    split_ifs with h <;> omega

private lemma mod_prime_pow_bezout {A B U₀ V₀ : ℤ[X]} (h : A * U₀ + B * V₀ = 1)
    {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    ∃ u v : ℤ[X],
      (∀ i : ℕ, ((p ^ e : ℕ) : ℤ) ∣ (A * u + B * v - 1).coeff i) ∧
      u.natDegree ≤ (e - 1) * bezoutStep A.natDegree B.natDegree + (B.natDegree - 1) ∧
      v.natDegree ≤ (e - 1) * bezoutStep A.natDegree B.natDegree + (A.natDegree - 1) := by
  obtain ⟨u₁, v₁, hdvd, hu₁, hv₁⟩ := mod_prime_bezout h hp
  let diff := A * u₁ + B * v₁ - 1
  have hdeg_diff : diff.natDegree ≤ bezoutStep A.natDegree B.natDegree :=
    bezout_step_bound hu₁ hv₁
  let W : ℤ[X] := ∑ i ∈ Finset.range (diff.natDegree + 1), C (-(diff.coeff i / (p : ℤ))) * X ^ i
  have hW_mul : C (p : ℤ) * W = 1 - (A * u₁ + B * v₁) := by
    ext k
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · have hd := hdvd k
      have hmul : (p : ℤ) * (diff.coeff k / (p : ℤ)) = diff.coeff k := Int.mul_ediv_cancel' hd
      have h1 : (1 - (A * u₁ + B * v₁)).coeff k = -(diff.coeff k) := by
        simp [diff]
      rw [h1, mul_neg, hmul]
    · have h0 : diff.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 : (1 - (A * u₁ + B * v₁)).coeff k = -(diff.coeff k) := by
        simp [diff]
      rw [h1, h0, neg_zero]
  have hW_deg : W.natDegree ≤ bezoutStep A.natDegree B.natDegree := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine (Finset.sup_le fun i hi => ?_).trans hdeg_diff
    rw [Finset.mem_range] at hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  -- Neumann series lift: `S = ∑_{j < e} (C p * W)^j`.
  let S : ℤ[X] := ∑ j ∈ Finset.range e, (C (p : ℤ) * W) ^ j
  have hS_deg : S.natDegree ≤ (e - 1) * bezoutStep A.natDegree B.natDegree := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ e - 1 := by omega
    calc ((C (p : ℤ) * W) ^ j).natDegree
        ≤ j * (C (p : ℤ) * W).natDegree := Polynomial.natDegree_pow_le
      _ ≤ j * W.natDegree := Nat.mul_le_mul_left j (Polynomial.natDegree_C_mul_le _ _)
      _ ≤ (e - 1) * bezoutStep A.natDegree B.natDegree := Nat.mul_le_mul hj_le hW_deg
  have hgeom : (1 - C (p : ℤ) * W) * S = 1 - (C (p : ℤ) * W) ^ e :=
    mul_neg_geom_sum (C (p : ℤ) * W) e
  have hAU : A * (u₁ * S) + B * (v₁ * S) - 1 = -(C ((p ^ e : ℕ) : ℤ) * W ^ e) := by
    have h1 : A * u₁ + B * v₁ = 1 - C (p : ℤ) * W := by linear_combination hW_mul
    calc A * (u₁ * S) + B * (v₁ * S) - 1
        = (A * u₁ + B * v₁) * S - 1 := by ring
      _ = (1 - C (p : ℤ) * W) * S - 1 := by rw [h1]
      _ = 1 - (C (p : ℤ) * W) ^ e - 1 := by rw [hgeom]
      _ = -(C ((p ^ e : ℕ) : ℤ) * W ^ e) := by
          rw [mul_pow, ← C_pow, Nat.cast_pow]
          ring
  refine ⟨u₁ * S, v₁ * S, ?_, ?_, ?_⟩
  · intro i
    rw [hAU, Polynomial.coeff_neg, Polynomial.coeff_C_mul]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  · refine Polynomial.natDegree_mul_le.trans ?_
    omega
  · refine Polynomial.natDegree_mul_le.trans ?_
    omega

/-- Coefficientwise Chinese Remainder Theorem on a `Finset ℕ` of pairwise coprime moduli. -/
private lemma int_crt_finset (F : Finset ℕ) (m : ℕ → ℕ) (a : ℕ → ℤ)
    (hcop : Set.Pairwise (F : Set ℕ) (fun i j => Nat.Coprime (m i) (m j))) :
    ∃ x : ℤ, ∀ i ∈ F, ((m i : ℤ) ∣ x - a i) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert p s hps ih =>
    have hcop_s : Set.Pairwise (s : Set ℕ) (fun i j => Nat.Coprime (m i) (m j)) :=
      hcop.mono (by simp)
    obtain ⟨x_s, hx_s⟩ := ih hcop_s
    let M : ℕ := ∏ q ∈ s, m q
    have hcop_pM : Nat.Coprime (m p) M :=
      Nat.Coprime.prod_right fun q hq =>
        hcop (Finset.mem_insert_self p s) (Finset.mem_insert_of_mem hq) (fun h => hps (h ▸ hq))
    have hbez : (1 : ℤ) = (m p : ℤ) * Int.gcdA (m p) M + (M : ℤ) * Int.gcdB (m p) M := by
      have hg := Int.gcd_eq_gcd_ab (m p : ℤ) (M : ℤ)
      have hgcd1 : Int.gcd (m p : ℤ) (M : ℤ) = 1 := by
        simpa [Int.gcd_natCast_natCast] using hcop_pM
      rw [hgcd1, Nat.cast_one] at hg
      exact hg
    let x : ℤ := a p * ((M : ℤ) * Int.gcdB (m p) M) + x_s * ((m p : ℤ) * Int.gcdA (m p) M)
    refine ⟨x, fun i hi => ?_⟩
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | his
    · refine ⟨(x_s - a i) * Int.gcdA (m i) M, ?_⟩
      linear_combination -(a i) * hbez
    · have hdvdM : (m i : ℤ) ∣ (M : ℤ) := by
        exact_mod_cast Finset.dvd_prod_of_mem m his
      obtain ⟨k, hk⟩ := hdvdM
      obtain ⟨c, hc⟩ := hx_s i his
      refine ⟨(a p - x_s) * k * Int.gcdB (m p) M + c, ?_⟩
      linear_combination -x_s * hbez + hc + (a p - x_s) * Int.gcdB (m p) M * hk

private theorem part3_resultant_bound :
    ∀ A B : ℤ[X], (∃ U₀ V₀ : ℤ[X], A * U₀ + B * V₀ = 1) →
      A.resultant B ≠ 0 ∧
      ∃ U V : ℤ[X], A * U + B * V = 1 ∧
        U.natDegree ≤
          maxPrimePowerExp (A.resultant B).natAbs * bezoutStep A.natDegree B.natDegree +
            (B.natDegree - 1) ∧
        V.natDegree ≤
          maxPrimePowerExp (A.resultant B).natAbs * bezoutStep A.natDegree B.natDegree +
            (A.natDegree - 1) := by
  intro A B ⟨U₀, V₀, hAB⟩
  have hres_ne : A.resultant B ≠ 0 := resultant_ne_zero_of_bezout hAB
  refine ⟨hres_ne, ?_⟩
  let n := A.natDegree
  let m := B.natDegree
  let R := A.resultant B
  let r := R.natAbs
  let E := maxPrimePowerExp r
  let D := bezoutStep n m
  have hr_pos : 0 < r := Int.natAbs_pos.mpr hres_ne
  -- Degenerate case `n = 0 ∧ m = 0`: evaluate at `0`.
  by_cases h00 : n = 0 ∧ m = 0
  · have hA_C : A = C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h00.1
    have hB_C : B = C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h00.2
    have h0 : A.coeff 0 * U₀.coeff 0 + B.coeff 0 * V₀.coeff 0 = 1 := by
      have := congrArg (fun P => P.coeff 0) hAB
      simpa [Polynomial.coeff_add, Polynomial.mul_coeff_zero] using this
    refine ⟨C (U₀.coeff 0), C (V₀.coeff 0), ?_, by simp, by simp⟩
    rw [hA_C, hB_C, ← C_mul, ← C_mul, ← C_add, h0, map_one]
  -- Nondegenerate case `n ≠ 0 ∨ m ≠ 0`: get resultant Bezout relation `A * S + B * T = C (r : ℤ)`.
  have hnm_ne : n ≠ 0 ∨ m ≠ 0 := by
    by_contra h
    push Not at h
    exact h00 h
  obtain ⟨S₀, T₀, hS₀_deg, hT₀_deg, hST₀⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant A B le_rfl le_rfl hnm_ne
  -- Flip sign if `R < 0` so `A * S + B * T = C (r : ℤ)`.
  obtain ⟨S, T, hS_deg, hT_deg, hST⟩ :
      ∃ S T : ℤ[X], S.degree < (m : WithBot ℕ) ∧ T.degree < (n : WithBot ℕ) ∧
        A * S + B * T = C (r : ℤ) := by
    rcases le_or_gt 0 R with hR_nonneg | hR_neg
    · refine ⟨S₀, T₀, hS₀_deg, hT₀_deg, ?_⟩
      rw [hST₀, show (r : ℤ) = R from Int.natAbs_of_nonneg hR_nonneg]
    · refine ⟨-S₀, -T₀, by simpa using hS₀_deg, by simpa using hT₀_deg, ?_⟩
      have hneg : (r : ℤ) = -R := by
        have := Int.ofNat_natAbs_of_nonpos hR_neg.le
        exact this
      rw [hneg, map_neg, ← hST₀]
      ring
  have hS_natDeg : S.natDegree ≤ m - 1 := by
    by_cases hS0 : S = 0
    · simp [hS0]
    · have : (S.natDegree : WithBot ℕ) < (m : WithBot ℕ) := by
        rwa [← Polynomial.degree_eq_natDegree hS0]
      have hlt : S.natDegree < m := WithBot.coe_lt_coe.mp this
      omega
  have hT_natDeg : T.natDegree ≤ n - 1 := by
    by_cases hT0 : T = 0
    · simp [hT0]
    · have : (T.natDegree : WithBot ℕ) < (n : WithBot ℕ) := by
        rwa [← Polynomial.degree_eq_natDegree hT0]
      have hlt : T.natDegree < n := WithBot.coe_lt_coe.mp this
      omega
  -- If `r = 1`, `A * S + B * T = 1` already achieves the exact field bound!
  by_cases hr1 : r = 1
  · refine ⟨S, T, ?_, hS_natDeg.trans (Nat.le_add_left _ _), hT_natDeg.trans (Nat.le_add_left _ _)⟩
    rw [hST, hr1, Nat.cast_one, map_one]
  -- Otherwise `r > 1`, so `E ≥ 1`; solve mod each `p ^ (r.factorization p)` and combine by CRT.
  have hr_gt1 : 1 < r := by omega
  have hE_ge1 : 1 ≤ E := by
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
    have hp_mem : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hr_pos.ne'⟩
    have h1 : 1 ≤ r.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime hr_pos.ne' hp_dvd
    exact h1.trans (Finset.le_sup (f := fun q => r.factorization q) hp_mem)
  have hmod_p : ∀ p ∈ r.primeFactors,
      ∃ u v : ℤ[X],
        (∀ i : ℕ, ((p ^ r.factorization p : ℕ) : ℤ) ∣ (A * u + B * v - 1).coeff i) ∧
        u.natDegree ≤ (E - 1) * D + (m - 1) ∧
        v.natDegree ≤ (E - 1) * D + (n - 1) := by
    intro p hp_mem
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
    have he_pos : 1 ≤ r.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp_prime hr_pos.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
    have he_le : r.factorization p ≤ E :=
      Finset.le_sup (f := fun q => r.factorization q) hp_mem
    obtain ⟨u, v, hdvd, hu, hv⟩ := mod_prime_pow_bezout hAB hp_prime he_pos
    refine ⟨u, v, hdvd, hu.trans ?_, hv.trans ?_⟩
    · exact Nat.add_le_add_right (Nat.mul_le_mul_right D (by omega)) _
    · exact Nat.add_le_add_right (Nat.mul_le_mul_right D (by omega)) _
  -- Build a choice function for each prime factor `p ∈ r.primeFactors`.
  let uP : ℕ → ℤ[X] := fun p =>
    if h : p ∈ r.primeFactors then Classical.choose (hmod_p p h) else 0
  let vP : ℕ → ℤ[X] := fun p =>
    if h : p ∈ r.primeFactors then Classical.choose (Classical.choose_spec (hmod_p p h)) else 0
  have huP_spec : ∀ p (hp : p ∈ r.primeFactors),
      (∀ i : ℕ, ((p ^ r.factorization p : ℕ) : ℤ) ∣ (A * uP p + B * vP p - 1).coeff i) ∧
      (uP p).natDegree ≤ (E - 1) * D + (m - 1) ∧
      (vP p).natDegree ≤ (E - 1) * D + (n - 1) := by
    intro p hp
    simp only [uP, vP, dif_pos hp]
    exact Classical.choose_spec (Classical.choose_spec (hmod_p p hp))
  let Mu : ℕ := (E - 1) * D + (m - 1)
  let Mv : ℕ := (E - 1) * D + (n - 1)
  have hcop : Set.Pairwise (r.primeFactors : Set ℕ)
      (fun p q => Nat.Coprime (p ^ r.factorization p) (q ^ r.factorization q)) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  -- CRT coefficientwise for `u_r` (degree ≤ `Mu`) and `v_r` (degree ≤ `Mv`).
  have hcrt_u : ∀ j : ℕ, ∃ c : ℤ, ∀ p ∈ r.primeFactors,
      ((p ^ r.factorization p : ℕ) : ℤ) ∣ c - (uP p).coeff j :=
    fun j => int_crt_finset r.primeFactors (fun p => p ^ r.factorization p) (fun p => (uP p).coeff j) hcop
  have hcrt_v : ∀ j : ℕ, ∃ c : ℤ, ∀ p ∈ r.primeFactors,
      ((p ^ r.factorization p : ℕ) : ℤ) ∣ c - (vP p).coeff j :=
    fun j => int_crt_finset r.primeFactors (fun p => p ^ r.factorization p) (fun p => (vP p).coeff j) hcop
  let ur : ℤ[X] := ∑ j ∈ Finset.range (Mu + 1), C (Classical.choose (hcrt_u j)) * X ^ j
  let vr : ℤ[X] := ∑ j ∈ Finset.range (Mv + 1), C (Classical.choose (hcrt_v j)) * X ^ j
  have hur_deg : ur.natDegree ≤ Mu := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
    rw [Finset.mem_range] at hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hvr_deg : vr.natDegree ≤ Mv := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
    rw [Finset.mem_range] at hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hur_cong : ∀ p ∈ r.primeFactors, ∀ j : ℕ,
      ((p ^ r.factorization p : ℕ) : ℤ) ∣ (ur - uP p).coeff j := by
    intro p hp j
    rw [Polynomial.coeff_sub]
    have hcoeff_ur : ur.coeff j = if j < Mu + 1 then Classical.choose (hcrt_u j) else 0 := by
      simp only [ur, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    rw [hcoeff_ur]
    split_ifs with hj
    · exact Classical.choose_spec (hcrt_u j) p hp
    · have h0 : (uP p).coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by have := (huP_spec p hp).2.1; omega)
      rw [h0, sub_self]
      exact dvd_zero _
  have hvr_cong : ∀ p ∈ r.primeFactors, ∀ j : ℕ,
      ((p ^ r.factorization p : ℕ) : ℤ) ∣ (vr - vP p).coeff j := by
    intro p hp j
    rw [Polynomial.coeff_sub]
    have hcoeff_vr : vr.coeff j = if j < Mv + 1 then Classical.choose (hcrt_v j) else 0 := by
      simp only [vr, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    rw [hcoeff_vr]
    split_ifs with hj
    · exact Classical.choose_spec (hcrt_v j) p hp
    · have h0 : (vP p).coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by have := (huP_spec p hp).2.2; omega)
      rw [h0, sub_self]
      exact dvd_zero _
  -- Hence `r ∣ (A * ur + B * vr - 1).coeff i` for every `i`.
  have hmod_r : ∀ i : ℕ, (r : ℤ) ∣ (A * ur + B * vr - 1).coeff i := by
    intro i
    have hmod_each : ∀ p ∈ r.primeFactors,
        ((p ^ r.factorization p : ℕ) : ℤ) ∣ (A * ur + B * vr - 1).coeff i := by
      intro p hp
      have hdecomp : A * ur + B * vr - 1 =
          A * (ur - uP p) + B * (vr - vP p) + (A * uP p + B * vP p - 1) := by ring
      rw [hdecomp, Polynomial.coeff_add, Polynomial.coeff_add]
      refine dvd_add (dvd_add ?_ ?_) ((huP_spec p hp).1 i)
      · rw [Polynomial.coeff_mul]
        exact Finset.dvd_sum fun ab _ => dvd_mul_of_dvd_right (hur_cong p hp ab.2) _
      · rw [Polynomial.coeff_mul]
        exact Finset.dvd_sum fun ab _ => dvd_mul_of_dvd_right (hvr_cong p hp ab.2) _
    have hprod_eq : ∏ p ∈ r.primeFactors, p ^ r.factorization p = r :=
      Nat.prod_factorization_pow_eq_self hr_pos.ne'
    have hprod_dvd : ∀ (F : Finset ℕ) (f : ℕ → ℕ) (k : ℕ),
        Set.Pairwise (F : Set ℕ) (fun p q => Nat.Coprime (f p) (f q)) →
        (∀ p ∈ F, f p ∣ k) → (∏ p ∈ F, f p) ∣ k := by
      classical
      intro F f k
      induction F using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a s has ih =>
        intro hpw hdvd
        rw [Finset.prod_insert has]
        have hcop_as : Nat.Coprime (f a) (∏ q ∈ s, f q) :=
          Nat.Coprime.prod_right fun q hq =>
            hpw (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hq)
              (fun h => has (h ▸ hq))
        exact hcop_as.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
          (ih (hpw.mono (by simp)) fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hdvd_nat : r ∣ ((A * ur + B * vr - 1).coeff i).natAbs := by
      rw [← hprod_eq]
      refine hprod_dvd r.primeFactors (fun p => p ^ r.factorization p) _ hcop fun p hp => ?_
      exact Int.natCast_dvd.mp (hmod_each p hp)
    exact Int.natCast_dvd.mpr hdvd_nat
  -- Write `1 - (A * ur + B * vr) = C (r : ℤ) * Q` with `Q.natDegree ≤ E * D`.
  let diffR := A * ur + B * vr - 1
  have hdiffR_deg : diffR.natDegree ≤ E * D := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [natDegree_one]
    refine max_le ?_ (Nat.zero_le _)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : n + Mu ≤ E * D := by
        have hstep : n + (m - 1) ≤ D := by
          dsimp only [D, bezoutStep]
          split_ifs with h <;> omega
        calc n + Mu = (E - 1) * D + (n + (m - 1)) := by dsimp only [Mu]; ring
          _ ≤ (E - 1) * D + D := Nat.add_le_add_left hstep _
          _ = E * D := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hE_ge1]
      omega
    · refine Polynomial.natDegree_mul_le.trans ?_
      have h2 : m + Mv ≤ E * D := by
        have hstep : m + (n - 1) ≤ D := by
          dsimp only [D, bezoutStep]
          split_ifs with h <;> omega
        calc m + Mv = (E - 1) * D + (m + (n - 1)) := by dsimp only [Mv]; ring
          _ ≤ (E - 1) * D + D := Nat.add_le_add_left hstep _
          _ = E * D := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hE_ge1]
      omega
  let Q : ℤ[X] := ∑ i ∈ Finset.range (diffR.natDegree + 1), C (-(diffR.coeff i / (r : ℤ))) * X ^ i
  have hQ_mul : C (r : ℤ) * Q = 1 - (A * ur + B * vr) := by
    ext k
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · have hmul : (r : ℤ) * (diffR.coeff k / (r : ℤ)) = diffR.coeff k :=
        Int.mul_ediv_cancel' (hmod_r k)
      have h1 : (1 - (A * ur + B * vr)).coeff k = -(diffR.coeff k) := by simp [diffR]
      rw [h1, mul_neg, hmul]
    · have h0 : diffR.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 : (1 - (A * ur + B * vr)).coeff k = -(diffR.coeff k) := by simp [diffR]
      rw [h1, h0, neg_zero]
  have hQ_deg : Q.natDegree ≤ E * D := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine (Finset.sup_le fun i hi => ?_).trans hdiffR_deg
    rw [Finset.mem_range] at hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  -- Final lift: `U = ur + S * Q`, `V = vr + T * Q`.
  refine ⟨ur + S * Q, vr + T * Q, ?_, ?_, ?_⟩
  · calc A * (ur + S * Q) + B * (vr + T * Q)
        = (A * ur + B * vr) + (A * S + B * T) * Q := by ring
      _ = (A * ur + B * vr) + C (r : ℤ) * Q := by rw [hST]
      _ = 1 := by rw [hQ_mul]; ring
  · change (ur + S * Q).natDegree ≤ E * D + (m - 1)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact hur_deg.trans (Nat.add_le_add_right (Nat.mul_le_mul_right D (by omega)) _)
    · by_cases hS0 : S = 0
      · simp [hS0]
      · refine Polynomial.natDegree_mul_le.trans ?_
        omega
  · change (vr + T * Q).natDegree ≤ E * D + (n - 1)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact hvr_deg.trans (Nat.add_le_add_right (Nat.mul_le_mul_right D (by omega)) _)
    · by_cases hT0 : T = 0
      · simp [hT0]
      · refine Polynomial.natDegree_mul_le.trans ?_
        omega

/-! ### Part (iv): Explicit degree-and-height bound via Leibniz expansion of the Sylvester matrix -/

private lemma coeff_natAbs_le_polyHeight (P : ℤ[X]) (i : ℕ) :
    (P.coeff i).natAbs ≤ polyHeight P := by
  by_cases hi : i < P.natDegree + 1
  · exact Finset.le_sup (f := fun j => (P.coeff j).natAbs) (Finset.mem_range.mpr hi)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Int.natAbs_zero]
    exact Nat.zero_le _

private lemma resultant_natAbs_le_factorial_mul_height_pow (A B : ℤ[X]) :
    let N := A.natDegree + B.natDegree
    let H := max (polyHeight A) (polyHeight B)
    (A.resultant B).natAbs ≤ N.factorial * H ^ N := by
  intro N H
  let M : Matrix (Fin N) (Fin N) ℤ := A.sylvester B A.natDegree B.natDegree
  have hentry : ∀ i j : Fin N, (M i j).natAbs ≤ H := by
    intro i j
    dsimp only [M, Polynomial.sylvester]
    refine Fin.addCases ?_ ?_ j
    · intro j₁
      simp only [Fin.addCases_left, Matrix.of_apply]
      split_ifs
      · exact (coeff_natAbs_le_polyHeight B _).trans (le_max_right _ _)
      · simp
    · intro j₂
      simp only [Fin.addCases_right, Matrix.of_apply]
      split_ifs
      · exact (coeff_natAbs_le_polyHeight A _).trans (le_max_left _ _)
      · simp
  change M.det.natAbs ≤ N.factorial * H ^ N
  rw [Matrix.det_apply]
  have hsum : (∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).natAbs ≤
      ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).natAbs := by
    have h1 := Finset.abs_sum_le_sum_abs (f := fun σ : Equiv.Perm (Fin N) =>
        Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i) (s := Finset.univ)
    have h2 : ∀ z : ℤ, (z.natAbs : ℤ) = |z| := fun z => Int.natCast_natAbs z
    zify
    simpa only [Int.natCast_natAbs] using h1
  refine hsum.trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).natAbs ≤ H ^ N := by
    intro σ
    have hsign : (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).natAbs =
        (∏ i : Fin N, M (σ i) i).natAbs := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    have hprod_abs : (∏ i : Fin N, M (σ i) i).natAbs = ∏ i : Fin N, (M (σ i) i).natAbs := by
      have hgen : ∀ s : Finset (Fin N),
          (∏ i ∈ s, M (σ i) i).natAbs = ∏ i ∈ s, (M (σ i) i).natAbs := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
          rw [Finset.prod_insert has, Finset.prod_insert has, Int.natAbs_mul, ih]
      exact hgen Finset.univ
    rw [hsign, hprod_abs]
    calc ∏ i : Fin N, (M (σ i) i).natAbs
        ≤ ∏ _i : Fin N, H := Finset.prod_le_prod' fun i _ => hentry (σ i) i
      _ = H ^ N := by simp
  calc ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).natAbs
      ≤ ∑ _σ : Equiv.Perm (Fin N), H ^ N := Finset.sum_le_sum fun σ _ => hterm σ
    _ = Fintype.card (Equiv.Perm (Fin N)) * H ^ N := by simp
    _ = N.factorial * H ^ N := by rw [Fintype.card_perm, Fintype.card_fin]

private lemma maxPrimePowerExp_le_log2 {r B : ℕ} (hr : 0 < r) (hB : r ≤ B) :
    maxPrimePowerExp r ≤ Nat.log 2 B := by
  have hpow : 2 ^ maxPrimePowerExp r ≤ r := by
    unfold maxPrimePowerExp
    by_cases hempty : r.primeFactors = ∅
    · rw [hempty, Finset.sup_empty]
      change 2 ^ 0 ≤ r
      rw [pow_zero]
      exact hr
    · obtain ⟨p, hp_mem, hp_eq⟩ := Finset.exists_mem_eq_sup r.primeFactors
        (Finset.nonempty_iff_ne_empty.mpr hempty) (fun q => r.factorization q)
      rw [hp_eq]
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
      have h2p : 2 ≤ p := hp_prime.two_le
      calc 2 ^ r.factorization p
          ≤ p ^ r.factorization p := Nat.pow_le_pow_left h2p _
        _ ≤ r := Nat.le_of_dvd hr (Nat.ordProj_dvd r p)
  exact Nat.le_log_of_pow_le (by norm_num) (hpow.trans hB)

private theorem part4_height_bound :
    ∀ A B : ℤ[X], (∃ U₀ V₀ : ℤ[X], A * U₀ + B * V₀ = 1) →
      let N := A.natDegree + B.natDegree
      let H := max (polyHeight A) (polyHeight B)
      (A.resultant B).natAbs ≤ N.factorial * H ^ N ∧
      maxPrimePowerExp (A.resultant B).natAbs ≤ Nat.log 2 (N.factorial * H ^ N) ∧
      ∃ U V : ℤ[X], A * U + B * V = 1 ∧
        U.natDegree ≤
          Nat.log 2 (N.factorial * H ^ N) * bezoutStep A.natDegree B.natDegree +
            (B.natDegree - 1) ∧
        V.natDegree ≤
          Nat.log 2 (N.factorial * H ^ N) * bezoutStep A.natDegree B.natDegree +
            (A.natDegree - 1) := by
  intro A B hgen
  dsimp only
  obtain ⟨hres_ne, U, V, hUV, hUdeg, hVdeg⟩ := part3_resultant_bound A B hgen
  have hres_le := resultant_natAbs_le_factorial_mul_height_pow A B
  have hE_le : maxPrimePowerExp (A.resultant B).natAbs ≤
      Nat.log 2 ((A.natDegree + B.natDegree).factorial *
        max (polyHeight A) (polyHeight B) ^ (A.natDegree + B.natDegree)) :=
    maxPrimePowerExp_le_log2 (Int.natAbs_pos.mpr hres_ne) hres_le
  refine ⟨hres_le, hE_le, U, V, hUV, ?_, ?_⟩
  · exact hUdeg.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hE_le) _)
  · exact hVdeg.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hE_le) _)

end OMA.S_mo_88524_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_88524_c2.main :=
  ⟨OMA.S_mo_88524_c2.Proof.part1_parent,
   OMA.S_mo_88524_c2.Proof.part2_no_deg_only_bound,
   OMA.S_mo_88524_c2.Proof.part3_resultant_bound,
   OMA.S_mo_88524_c2.Proof.part4_height_bound⟩
