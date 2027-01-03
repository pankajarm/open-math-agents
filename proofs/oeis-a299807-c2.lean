import OMAStatements.S_oeis_a299807_c2
import Mathlib

/-!
# Proof of A299807 (Corrected Edition)

Credits: @pankajarm (corrected edition oeis-a299807-c2), extending @xor2k (parent statement
PR 39551 and first proof PR 39557), @colorcatalyst (shorter proof PR 52504), and @Rolandjg
(current proof on main, PR 129631, whose prime-row proof is adapted below).
-/

namespace A299807C2Proof

open Finset
open OMA.S_oeis_a299807_c2

/-! ### Part 1: Parent prime-row theorem (adapted from @Rolandjg, PR 129631) -/

private theorem sum_eq (p : ℕ) (ζ : ℂ) (m : Multiset (Fin p)) :
    (m.map (fun i : Fin p => ζ ^ (i : ℕ))).sum = ∑ i : Fin p, (m.count i : ℂ) * ζ ^ (i : ℕ) := by
  rw [sum_multiset_map_count, sum_subset (subset_univ _)]
  · exact sum_congr rfl fun i _ => by simp
  · intro i _ hi
    simp [Multiset.count_eq_zero.mpr (by simpa using hi)]

private theorem inj_prime (p k : ℕ) [hp : Fact p.Prime] (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) :
    Function.Injective (fun m : Sym (Fin p) k =>
      ((m : Multiset (Fin p)).map (fun i : Fin p => ζ ^ (i : ℕ))).sum) := by
  intro m m' hmm
  simp only [sum_eq] at hmm
  let a : Fin p → ℤ := fun i =>
    ((m : Multiset (Fin p)).count i : ℤ) - ((m' : Multiset (Fin p)).count i : ℤ)
  have h0 : ∑ i, (a i : ℂ) * ζ ^ (i : ℕ) = 0 := by
    simp only [a, Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib, hmm, sub_self]
  have heq := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp.out hζ a).mp h0
  have hsum : ∑ i, a i = 0 := by
    simp only [a, sum_sub_distrib]
    rw [← Nat.cast_sum, ← Nat.cast_sum, Multiset.sum_count_eq_card (by simp),
      Multiset.sum_count_eq_card (by simp)]
    simp
  have hz (i : Fin p) : a i = 0 := by
    have h : (p : ℤ) * a i = 0 := by simpa only [fun j => heq j i,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hp.out.ne_zero)
  apply Sym.coe_injective
  ext i
  exact_mod_cast sub_eq_zero.mp (hz i)

private theorem T_eq_prime (p k : ℕ) (hp : p.Prime) :
    T p k = Nat.choose (k + p - 1) (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ p := ⟨_, Complex.isPrimitiveRoot_exp p hp.ne_zero⟩
  have hset : {z : ℂ | ∃ s : Multiset ℂ, Multiset.card s = k ∧ (∀ x ∈ s, x ^ p = 1) ∧ s.sum = z}
      = Set.range (fun m : Sym (Fin p) k =>
        ((m : Multiset (Fin p)).map (fun i : Fin p => ζ ^ (i : ℕ))).sum) := by
    ext z
    constructor
    · rintro ⟨s, hs, hroot, rfl⟩
      have hex : ∀ x : ℂ, ∃ i : Fin p, x ^ p = 1 → ζ ^ (i : ℕ) = x := fun x => by
        by_cases hx : x ^ p = 1
        · obtain ⟨i, hi, hix⟩ := hζ.eq_pow_of_pow_eq_one hx
          exact ⟨⟨i, hi⟩, fun _ => hix⟩
        · exact ⟨⟨0, hp.pos⟩, (hx ·|>.elim)⟩
      choose e he using hex
      refine ⟨⟨s.map e, by simpa using hs⟩, ?_⟩
      simp only [Sym.coe_mk, Multiset.map_map]
      congr 1
      conv_rhs => rw [← Multiset.map_id s]
      exact Multiset.map_congr rfl fun x hx => he x (hroot x hx)
    · rintro ⟨m, rfl⟩
      refine ⟨_, by simp, ?_, rfl⟩
      intro x hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  unfold T
  rw [hset, Set.ncard_range_of_injective (inj_prime p k ζ hζ), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  have := hp.pos
  rw [add_comm k p]
  exact Nat.choose_symm_of_eq_add (by omega)

private theorem parent_part :
    ∀ p : ℕ, p.Prime →
      (∀ k : ℕ, T p k = Nat.choose (k + p - 1) (p - 1)) ∧
      PowerSeries.mk (fun k => (T p k : ℚ)) * (1 - PowerSeries.X) ^ p = 1 := by
  intro p hp
  refine ⟨fun k => T_eq_prime p k hp, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  simpa [T_eq_prime _ _ hp, add_comm] using
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℚ d

/-! ### Part 2: Cross-polytope bijection for row `2^(m+1)` -/

private lemma pow_half_eq_neg_one (d : ℕ) (hd : 0 < d) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ (2 * d)) : ζ ^ d = -1 := by
  have hsq : (ζ ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hζ.pow_eq_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hneg
  · exfalso
    have hdiv := hζ.dvd_of_pow_eq_one d h1
    have hle := Nat.le_of_dvd hd hdiv
    omega
  · exact hneg

private lemma lin_indep_pow_two (m : ℕ) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ (2 ^ (m + 1))) (a : Fin (2 ^ m) → ℤ)
    (h0 : ∑ j : Fin (2 ^ m), (a j : ℂ) * ζ ^ (j : ℕ) = 0) :
    ∀ j : Fin (2 ^ m), a j = 0 := by
  let n : ℕ := 2 ^ (m + 1)
  have hn : 0 < n := by positivity
  let P : Polynomial ℚ := ∑ j : Fin (2 ^ m), Polynomial.C (a j : ℚ) * Polynomial.X ^ (j : ℕ)
  have hP_eval : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      eq_ratCast, Rat.cast_intCast]
    exact h0
  have hirr : Irreducible (Polynomial.cyclotomic n ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hn
  have hmonic : (Polynomial.cyclotomic n ℚ).Monic :=
    Polynomial.cyclotomic.monic n ℚ
  have hroot : Polynomial.aeval ζ (Polynomial.cyclotomic n ℚ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Polynomial.map_cyclotomic n (algebraMap ℚ ℂ)]
    exact hζ.isRoot_cyclotomic hn
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic n ℚ :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm
  have hdvd : Polynomial.cyclotomic n ℚ ∣ P := by
    rw [← hmin]
    exact minpoly.dvd ℚ ζ hP_eval
  have hdeg_cyc : (Polynomial.cyclotomic n ℚ).natDegree = 2 ^ m := by
    rw [Polynomial.natDegree_cyclotomic]
    have htot := Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos m)
    simpa [n] using htot
  have hP_zero : P = 0 := by
    by_contra hne
    have hle : (Polynomial.cyclotomic n ℚ).natDegree ≤ P.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt : P.natDegree < 2 ^ m := by
      have hsub : P.natDegree ≤ (Finset.univ : Finset (Fin (2 ^ m))).sup
          (fun j => (Polynomial.C (a j : ℚ) * Polynomial.X ^ (j : ℕ)).natDegree) :=
        Polynomial.natDegree_sum_le _ _
      have hsup : (Finset.univ : Finset (Fin (2 ^ m))).sup
          (fun j => (Polynomial.C (a j : ℚ) * Polynomial.X ^ (j : ℕ)).natDegree) < 2 ^ m := by
        rw [Finset.sup_lt_iff (by positivity : 0 < 2 ^ m)]
        intro j _
        calc (Polynomial.C (a j : ℚ) * Polynomial.X ^ (j : ℕ)).natDegree
            ≤ (Polynomial.C (a j : ℚ)).natDegree + (Polynomial.X ^ (j : ℕ)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + (j : ℕ) := by simp
          _ < 2 ^ m := by simp
      omega
    omega
  intro j
  have hcoeff : P.coeff (j : ℕ) = 0 := by rw [hP_zero]; simp
  have hcoeff' : P.coeff (j : ℕ) = (a j : ℚ) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hq : (a j : ℚ) = 0 := by rw [← hcoeff', hcoeff]
  exact_mod_cast hq

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (d : ℕ) (f : Fin (2 * d) → M) :
    ∑ i : Fin (2 * d), f i =
      ∑ j : Fin d, (f ⟨j.1, by omega⟩ + f ⟨d + j.1, by omega⟩) := by
  let e : Fin (d + d) ≃ Fin (2 * d) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show e (Fin.castAdd d j) = ⟨j.1, by omega⟩ from by ext; simp [e],
      show e (Fin.natAdd d j) = ⟨d + j.1, by omega⟩ from by ext; simp [e, add_comm]]

private lemma int_sub_natAbs_le_add (a b : ℕ) : ((a : ℤ) - (b : ℤ)).natAbs ≤ a + b := by
  omega

private lemma int_sub_natAbs_mod_two (a b : ℕ) :
    ((a : ℤ) - (b : ℤ)).natAbs % 2 = (a + b) % 2 := by
  omega

private lemma T_pow_two_eq_ncard (m k : ℕ) :
    T (2 ^ (m + 1)) k = Set.ncard (crossPolytopePoints (2 ^ m) k) := by
  let d : ℕ := 2 ^ m
  have hd : 0 < d := by positivity
  have hn_eq : 2 ^ (m + 1) = 2 * d := by dsimp [d]; ring
  have hn_ne : 2 ^ (m + 1) ≠ 0 := by positivity
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2 ^ (m + 1)) :=
    ⟨_, Complex.isPrimitiveRoot_exp (2 ^ (m + 1)) hn_ne⟩
  have hζ2d : IsPrimitiveRoot ζ (2 * d) := hn_eq ▸ hζ
  have hζd : ζ ^ d = -1 := pow_half_eq_neg_one d hd ζ hζ2d
  let Φ : (Fin d → ℤ) → ℂ := fun v => ∑ j : Fin d, (v j : ℂ) * ζ ^ (j : ℕ)
  have hΦ_inj : Function.Injective Φ := by
    intro v w hvw
    have h0 : ∑ j : Fin d, ((v j - w j : ℤ) : ℂ) * ζ ^ (j : ℕ) = 0 := by
      simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hvw
    have hz := lin_indep_pow_two m ζ hζ (fun j => v j - w j) h0
    ext j
    exact sub_eq_zero.mp (hz j)
  have himg : Φ '' crossPolytopePoints d k =
      {z : ℂ | ∃ s : Multiset ℂ, Multiset.card s = k ∧
        (∀ x ∈ s, x ^ (2 ^ (m + 1)) = 1) ∧ s.sum = z} := by
    ext z
    constructor
    · rintro ⟨v, ⟨hv_le, hv_mod⟩, rfl⟩
      let S : ℕ := ∑ j : Fin d, (v j).natAbs
      have h2dvd : 2 ∣ (k - S) := by omega
      let r : ℕ := (k - S) / 2
      have hk_eq : S + 2 * r = k := by omega
      let posPart : Fin d → Multiset ℂ := fun j =>
        if 0 ≤ v j then Multiset.replicate (v j).natAbs (ζ ^ (j : ℕ))
        else Multiset.replicate (v j).natAbs (ζ ^ (d + (j : ℕ)))
      let s : Multiset ℂ :=
        (∑ j : Fin d, posPart j) + Multiset.replicate r (1 : ℂ) + Multiset.replicate r (-1 : ℂ)
      refine ⟨s, ?_, ?_, ?_⟩
      · have hcard_part : ∀ j : Fin d, Multiset.card (posPart j) = (v j).natAbs := by
          intro j
          dsimp [posPart]
          split_ifs <;> simp
        simp only [s, Multiset.card_add, Multiset.card_sum, hcard_part, Multiset.card_replicate]
        change S + r + r = k
        omega
      · intro x hx
        simp only [s, Multiset.mem_add, Multiset.mem_sum, Finset.mem_univ, true_and,
          Multiset.mem_replicate] at hx
        rcases hx with (⟨j, hj⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
        · dsimp [posPart] at hj
          split_ifs at hj
          · rw [(Multiset.mem_replicate.mp hj).2]
            rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
          · rw [(Multiset.mem_replicate.mp hj).2]
            rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
        · exact one_pow _
        · rw [hn_eq, pow_mul]
          norm_num
      · have hsum_part : ∀ j : Fin d, (posPart j).sum = (v j : ℂ) * ζ ^ (j : ℕ) := by
          intro j
          dsimp [posPart]
          split_ifs with hge
          · rw [Multiset.sum_replicate, nsmul_eq_mul]
            congr 1
            have hpos : ((v j).natAbs : ℤ) = v j := Int.natAbs_of_nonneg hge
            rw [← Int.cast_natCast, hpos]
          · rw [Multiset.sum_replicate, nsmul_eq_mul, pow_add, hζd]
            have hneg : -((v j).natAbs : ℤ) = v j := by omega
            have hnegC : -((v j).natAbs : ℂ) = (v j : ℂ) := by exact_mod_cast hneg
            calc ((v j).natAbs : ℂ) * (-1 * ζ ^ (j : ℕ))
                = -((v j).natAbs : ℂ) * ζ ^ (j : ℕ) := by ring
              _ = (v j : ℂ) * ζ ^ (j : ℕ) := by rw [hnegC]
        simp only [s, Multiset.sum_add, Multiset.sum_sum, hsum_part, Multiset.sum_replicate,
          nsmul_eq_mul]
        change Φ v + (r : ℂ) * 1 + (r : ℂ) * -1 = Φ v
        ring
    · rintro ⟨s, hs, hroot, rfl⟩
      have hex : ∀ x : ℂ, ∃ i : Fin (2 * d), x ^ (2 * d) = 1 → ζ ^ (i : ℕ) = x := fun x => by
        by_cases hx : x ^ (2 * d) = 1
        · obtain ⟨i, hi, hix⟩ := hζ2d.eq_pow_of_pow_eq_one hx
          exact ⟨⟨i, hi⟩, fun _ => hix⟩
        · exact ⟨⟨0, by omega⟩, (hx ·|>.elim)⟩
      choose e he using hex
      let ms : Multiset (Fin (2 * d)) := s.map e
      have hs_eq : s = ms.map (fun i : Fin (2 * d) => ζ ^ (i : ℕ)) := by
        simp only [ms, Multiset.map_map]
        conv_lhs => rw [← Multiset.map_id s]
        exact Multiset.map_congr rfl fun x hx => (he x (hn_eq ▸ hroot x hx)).symm
      let c : Fin (2 * d) → ℕ := fun i => ms.count i
      have hc_sum : ∑ i : Fin (2 * d), c i = k := by
        dsimp [c]
        rw [Multiset.sum_count_eq_card (by simp)]
        simpa [ms] using hs
      let v : Fin d → ℤ := fun j =>
        (c ⟨j.1, by omega⟩ : ℤ) - (c ⟨d + j.1, by omega⟩ : ℤ)
      refine ⟨v, ?_, ?_⟩
      · have hsplit : ∑ i : Fin (2 * d), c i =
            ∑ j : Fin d, (c ⟨j.1, by omega⟩ + c ⟨d + j.1, by omega⟩) :=
          sum_fin_two_mul d c
        constructor
        · calc ∑ j : Fin d, (v j).natAbs
              ≤ ∑ j : Fin d, (c ⟨j.1, by omega⟩ + c ⟨d + j.1, by omega⟩) :=
                Finset.sum_le_sum fun j _ => int_sub_natAbs_le_add _ _
            _ = ∑ i : Fin (2 * d), c i := hsplit.symm
            _ = k := hc_sum
        · have hmod : (∑ j : Fin d, (v j).natAbs) % 2 =
              (∑ j : Fin d, (c ⟨j.1, by omega⟩ + c ⟨d + j.1, by omega⟩)) % 2 := by
            induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              have h1 : (v a).natAbs % 2 = (c ⟨a.1, by omega⟩ + c ⟨d + a.1, by omega⟩) % 2 :=
                int_sub_natAbs_mod_two (c ⟨a.1, by omega⟩) (c ⟨d + a.1, by omega⟩)
              omega
          rw [hmod, ← hsplit, hc_sum]
      · rw [hs_eq, sum_eq]
        change (∑ j : Fin d, (v j : ℂ) * ζ ^ (j : ℕ)) =
          ∑ i : Fin (2 * d), (c i : ℂ) * ζ ^ (i : ℕ)
        rw [sum_fin_two_mul d (fun i => (c i : ℂ) * ζ ^ (i : ℕ))]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [v, Int.cast_sub, Int.cast_natCast, pow_add, hζd]
        ring
  unfold T
  rw [← himg, Set.ncard_image_of_injective _ hΦ_inj]

/-! ### Part 3: Generating function of the `d`-dimensional cross-polytope -/

private noncomputable def crossPolytopeSphere (d s : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(s : ℤ)) (s : ℤ))).filter
    (fun v => ∑ j : Fin d, (v j).natAbs = s)

private lemma mem_crossPolytopeSphere (d s : ℕ) (v : Fin d → ℤ) :
    v ∈ crossPolytopeSphere d s ↔ ∑ j : Fin d, (v j).natAbs = s := by
  simp only [crossPolytopeSphere, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h j
  have hj : (v j).natAbs ≤ ∑ i : Fin d, (v i).natAbs :=
    Finset.single_le_sum (f := fun i : Fin d => (v i).natAbs)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

private noncomputable def ballFinset (d k : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(k : ℤ)) (k : ℤ))).filter
    (fun v => (∑ j : Fin d, (v j).natAbs) ≤ k ∧ (∑ j : Fin d, (v j).natAbs) % 2 = k % 2)

private lemma coe_ballFinset (d k : ℕ) :
    (ballFinset d k : Set (Fin d → ℤ)) = crossPolytopePoints d k := by
  ext v
  simp only [Finset.mem_coe, ballFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    crossPolytopePoints, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hv j
  have hj : (v j).natAbs ≤ ∑ i : Fin d, (v i).natAbs :=
    Finset.single_le_sum (f := fun i : Fin d => (v i).natAbs)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

private lemma ncard_crossPolytopePoints (d k : ℕ) :
    Set.ncard (crossPolytopePoints d k) = (ballFinset d k).card := by
  rw [← coe_ballFinset, Set.ncard_coe_finset]

private lemma ball_card_zero (d : ℕ) : (ballFinset d 0).card = (crossPolytopeSphere d 0).card := by
  congr 1
  ext v
  simp only [ballFinset, crossPolytopeSphere, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_Icc]
  constructor
  · rintro ⟨h1, hle, _⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, heq⟩; exact ⟨h1, by omega, by omega⟩

private lemma ball_card_one (d : ℕ) : (ballFinset d 1).card = (crossPolytopeSphere d 1).card := by
  congr 1
  ext v
  simp only [ballFinset, crossPolytopeSphere, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_Icc]
  constructor
  · rintro ⟨h1, hle, hmod⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, heq⟩; exact ⟨h1, by omega, by omega⟩

private lemma ball_card_add_two (d k : ℕ) :
    (ballFinset d (k + 2)).card = (ballFinset d k).card + (crossPolytopeSphere d (k + 2)).card := by
  have hunion : ballFinset d (k + 2) = ballFinset d k ∪ crossPolytopeSphere d (k + 2) := by
    ext v
    rw [Finset.mem_union, ← Finset.mem_coe, ← Finset.mem_coe, coe_ballFinset, coe_ballFinset,
      mem_crossPolytopeSphere]
    simp only [crossPolytopePoints, Set.mem_ofPred_eq]
    omega
  have hdisj : Disjoint (ballFinset d k) (crossPolytopeSphere d (k + 2)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [← Finset.mem_coe, coe_ballFinset] at hv1
    rw [mem_crossPolytopeSphere] at hv2
    simp only [crossPolytopePoints, Set.mem_ofPred_eq] at hv1
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private noncomputable def sphereGF (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun s => ((crossPolytopeSphere d s).card : ℚ))

private noncomputable def ballGF (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun k => ((ballFinset d k).card : ℚ))

private lemma one_sub_X_sq_mul_ballGF (d : ℕ) :
    (1 - PowerSeries.X ^ 2) * ballGF d = sphereGF d := by
  ext n
  have hsub : PowerSeries.coeff n ((1 - PowerSeries.X ^ 2) * ballGF d) =
      PowerSeries.coeff n (ballGF d) - PowerSeries.coeff n (PowerSeries.X ^ 2 * ballGF d) := by
    rw [sub_mul, one_mul, map_sub]
  rw [hsub]
  rcases n with _ | _ | k
  · simp [ballGF, sphereGF, ball_card_zero, PowerSeries.coeff_X_pow_mul']
  · simp [ballGF, sphereGF, ball_card_one, PowerSeries.coeff_X_pow_mul']
  · rw [show (k + 2 : ℕ) = k + 2 from rfl]
    simp only [ballGF, sphereGF, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    have hge : 2 ≤ k + 2 := by omega
    simp only [hge, ↓reduceIte, Nat.add_sub_cancel, ball_card_add_two, Nat.cast_add]
    ring

private def zWeight (a : ℕ) : ℕ := if a = 0 then 1 else 2

private lemma card_int_natAbs_eq (a : ℕ) :
    ((Finset.Icc (-(a : ℤ)) (a : ℤ)).filter (fun z : ℤ => z.natAbs = a)).card = zWeight a := by
  rcases a with _ | a
  · decide
  · have heq : (Finset.Icc (-((a + 1 : ℕ) : ℤ)) ((a + 1 : ℕ) : ℤ)).filter
        (fun z : ℤ => z.natAbs = a + 1) = {-((a + 1 : ℕ) : ℤ), ((a + 1 : ℕ) : ℤ)} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [heq, Finset.card_pair (by omega)]
    simp [zWeight]

private lemma sphere_card_zero_dim (s : ℕ) :
    (crossPolytopeSphere 0 s).card = if s = 0 then 1 else 0 := by
  rcases s with _ | s
  · have heq : crossPolytopeSphere 0 0 = {Fin.elim0} := by
      ext v
      simp only [mem_crossPolytopeSphere, Finset.univ_eq_empty, Finset.sum_empty,
        Finset.mem_singleton, true_iff]
      ext i
      exact Fin.elim0 i
    rw [heq, Finset.card_singleton]
    rfl
  · have heq : crossPolytopeSphere 0 (s + 1) = ∅ := by
      ext v
      simp [mem_crossPolytopeSphere]
    rw [heq, Finset.card_empty]
    rfl

private lemma sphere_card_succ_dim (d s : ℕ) :
    (crossPolytopeSphere (d + 1) s).card =
      ∑ a ∈ Finset.range (s + 1), zWeight a * (crossPolytopeSphere d (s - a)).card := by
  let fiber : ℕ → Finset (Fin (d + 1) → ℤ) := fun a =>
    (crossPolytopeSphere (d + 1) s).filter (fun v => (v 0).natAbs = a)
  have hpart : crossPolytopeSphere (d + 1) s = (Finset.range (s + 1)).biUnion fiber := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_range, fiber, Finset.mem_filter]
    constructor
    · intro hv
      have hv' := (mem_crossPolytopeSphere (d + 1) s v).mp hv
      have h0 : (v 0).natAbs ≤ s := by
        have := Finset.single_le_sum (fun i _ => Nat.zero_le (v i).natAbs) (Finset.mem_univ (0 : Fin (d + 1)))
        omega
      exact ⟨(v 0).natAbs, by omega, hv, rfl⟩
    · rintro ⟨_, _, hv, _⟩
      exact hv
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (s + 1))) fiber := by
    intro a _ b _ hab
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hva hvb
    simp only [fiber, Finset.mem_filter] at hva hvb
    exact hab (hva.2.symm.trans hvb.2)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_le : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [← card_int_natAbs_eq a, ← Finset.card_product]
  refine Finset.card_bij
    (fun v _ => (v 0, fun j : Fin d => v j.succ))
    ?_ ?_ ?_
  · intro v hv
    simp only [fiber, Finset.mem_filter, mem_crossPolytopeSphere] at hv
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, mem_crossPolytopeSphere]
    have hsum := hv.1
    rw [Fin.sum_univ_succ] at hsum
    refine ⟨⟨by omega, hv.2⟩, by omega⟩
  · intro v1 _ v2 _ h
    simp only [Prod.mk.injEq] at h
    ext i
    refine Fin.cases h.1 (fun j => congrFun h.2 j) i
  · rintro ⟨z0, w⟩ hw
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, mem_crossPolytopeSphere] at hw
    refine ⟨Fin.cons z0 w, ?_, ?_⟩
    · simp only [fiber, Finset.mem_filter, mem_crossPolytopeSphere, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      exact ⟨by omega, hw.1.2⟩
    · simp

private lemma coeff_mul_eq_sum_range (A B : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (A * B) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i A * PowerSeries.coeff (n - i) B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B) n]

private def weightGF : PowerSeries ℚ :=
  PowerSeries.mk (fun a => (zWeight a : ℚ))

private lemma one_sub_X_mul_weightGF :
    (1 - PowerSeries.X) * weightGF = 1 + PowerSeries.X := by
  ext n
  have hsub : PowerSeries.coeff n ((1 - PowerSeries.X) * weightGF) =
      PowerSeries.coeff n weightGF - PowerSeries.coeff n (PowerSeries.X * weightGF) := by
    rw [sub_mul, one_mul, map_sub]
  rw [hsub]
  rcases n with _ | _ | k
  · simp [weightGF, zWeight]
  · simp [weightGF, zWeight]; norm_num
  · simp only [weightGF, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, map_add,
      PowerSeries.coeff_one, PowerSeries.coeff_X, zWeight]
    norm_num

private lemma sphereGF_zero : sphereGF 0 = 1 := by
  ext s
  simp [sphereGF, sphere_card_zero_dim, PowerSeries.coeff_one]

private lemma sphereGF_succ (d : ℕ) : sphereGF (d + 1) = weightGF * sphereGF d := by
  ext s
  rw [coeff_mul_eq_sum_range]
  simp only [sphereGF, weightGF, PowerSeries.coeff_mk, sphere_card_succ_dim, Nat.cast_sum,
    Nat.cast_mul]

private lemma one_sub_X_pow_mul_sphereGF (d : ℕ) :
    (1 - PowerSeries.X) ^ d * sphereGF d = (1 + PowerSeries.X) ^ d := by
  induction d with
  | zero => simp [sphereGF_zero]
  | succ d ih =>
    rw [sphereGF_succ]
    calc (1 - PowerSeries.X) ^ (d + 1) * (weightGF * sphereGF d)
        = ((1 - PowerSeries.X) * weightGF) * ((1 - PowerSeries.X) ^ d * sphereGF d) := by ring
      _ = (1 + PowerSeries.X) * (1 + PowerSeries.X) ^ d := by rw [one_sub_X_mul_weightGF, ih]
      _ = (1 + PowerSeries.X) ^ (d + 1) := by ring

private lemma ballGF_eq (d : ℕ) (hd : 1 ≤ d) :
    ballGF d * (1 - PowerSeries.X) ^ (d + 1) = (1 + PowerSeries.X) ^ (d - 1) := by
  have hmul : (1 + PowerSeries.X) * (ballGF d * (1 - PowerSeries.X) ^ (d + 1)) =
      (1 + PowerSeries.X) * (1 + PowerSeries.X) ^ (d - 1) := by
    have h1 : (1 + PowerSeries.X) * (ballGF d * (1 - PowerSeries.X) ^ (d + 1)) =
        (1 - PowerSeries.X) ^ d * ((1 - PowerSeries.X ^ 2) * ballGF d) := by ring
    rw [h1, one_sub_X_sq_mul_ballGF, one_sub_X_pow_mul_sphereGF]
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hne : (1 + PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h0 := congrArg (PowerSeries.coeff 0) h
    simp at h0
  exact mul_left_cancel₀ hne hmul

private theorem pow_two_part (m : ℕ) :
    PowerSeries.mk (fun k => (T (2 ^ (m + 1)) k : ℚ)) * (1 - PowerSeries.X) ^ (2 ^ m + 1) =
      (1 + PowerSeries.X) ^ (2 ^ m - 1) ∧
    ∀ k : ℕ, T (2 ^ (m + 1)) k = Set.ncard (crossPolytopePoints (2 ^ m) k) := by
  have hncard : ∀ k : ℕ, T (2 ^ (m + 1)) k = Set.ncard (crossPolytopePoints (2 ^ m) k) :=
    T_pow_two_eq_ncard m
  refine ⟨?_, hncard⟩
  have hgf : PowerSeries.mk (fun k => (T (2 ^ (m + 1)) k : ℚ)) = ballGF (2 ^ m) := by
    ext k
    simp only [ballGF, PowerSeries.coeff_mk, hncard, ncard_crossPolytopePoints]
  rw [hgf]
  exact ballGF_eq (2 ^ m) (Nat.one_le_two_pow)

end A299807C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a299807_c2.main :=
  ⟨A299807C2Proof.parent_part, A299807C2Proof.pow_two_part⟩
