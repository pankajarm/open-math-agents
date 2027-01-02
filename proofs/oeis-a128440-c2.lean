import OMAStatements.S_oeis_a128440_c2

/-!
# Proof of `oeis-a128440-c2`

- Part 1 (`disjoint_rows`): Kimberling's disjointness conjecture via complementary Beatty
  sequences, preserved from `proofs/oeis-a128440.lean` (`@Masquer` PR 42684; shortened on main
  by `@ANaka`).
- Part 2 (`rank_row_odd`, `rank_row_even`): From row disjointness and positivity of `φ^(2n-1)`,
  `T (2n) k < T (2n - 1) j ↔ k * φ < j` and `T (2n - 1) j < T (2n) k ↔ j < k * φ`. Counting the
  finite sets `{j' ≥ 1 | T (2n - 1) j' ≤ x}` and `{k' ≥ 1 | T (2n) k' ≤ x}` yields
  `rankIn n (T (2n - 1) j) = j + ⌊j / φ⌋ = ⌊j * φ⌋ = T 1 j` and
  `rankIn n (T (2n) k) = k + ⌊k * φ⌋ = ⌊k * φ^2⌋ = T 2 k`.
- Part 3 (`rank_order_bijection`): Strict monotonicity of `rankIn n` on `jointSet n` follows from
  finiteness of lower segments, and surjectivity onto `ℤ_{≥ 1}` follows from the complementary
  Beatty partition of rows 1 and 2 (`1/φ + 1/φ^2 = 1`).
- Part 4 (`fib_decomp`): Direct from `Real.goldenRatio_mul_fib_succ_add_fib`.

Credit: `@pankajarm`; extending `oeis-a128440` by `@trador01` (statement, PR 39069),
`@Masquer` (first proof, PR 42684), and `@ANaka` (current shortened proof on main).
-/

namespace A128440C2

open Real OMA.S_oeis_a128440_c2

private lemma different {r s : ℝ} (h : r.HolderConjugate s) (hs : Irrational s)
    (i j : ℤ) (hj : 0 < j) : beattySeq r i ≠ beattySeq s j := by
  intro e
  have mem : beattySeq r i ∈ {beattySeq s k | k > 0} := ⟨j, hj, e.symm⟩
  rw [← hs.beattySeq'_pos_eq] at mem
  obtain ⟨k, _, hk⟩ := mem
  have hc : beattySeq r i ∈ {beattySeq' s k | k} := ⟨k, hk⟩
  rw [← compl_beattySeq h] at hc
  exact hc ⟨i, rfl⟩

private lemma disjoint_rows :
    ∀ n : ℕ, 1 ≤ n → ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → T (2 * n - 1) j ≠ T (2 * n) k := by
  intro n hn j k _ hk
  let t := 2 * n - 1
  change T t j ≠ T (2 * n) k
  rw [show 2 * n = t + 1 by dsimp [t]; omega]
  let a := Nat.fib (t + 1)
  let b := Nat.fib t
  let x := goldenRatio ^ t
  have ht : 0 < t := by dsimp [t]; omega
  have ha : 0 < a := Nat.fib_pos.mpr (by omega)
  have hb : 0 < b := Nat.fib_pos.mpr ht
  have hp := goldenRatio_pos
  have hx : 0 < x := pow_pos hp t
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have eqn : goldenRatio * a + b = x * goldenRatio := by
    simpa [x, a, b, pow_succ] using goldenRatio_mul_fib_succ_add_fib t
  have conj : (x / a).HolderConjugate (x * goldenRatio / b) := by
    apply holderConjugate_iff.mpr
    constructor
    · apply (lt_div_iff₀ ha').mpr
      rw [one_mul]
      apply (mul_lt_mul_iff_left₀ hp).mp
      nlinarith only [eqn, hb']
    · simp only [inv_div]
      rw [← mul_div_mul_right (a : ℝ) x hp.ne', ← add_div]
      apply (div_eq_one_iff_eq (mul_pos hx hp).ne').mpr
      linarith only [eqn, mul_comm goldenRatio (a : ℝ)]
  have irr : Irrational (x * goldenRatio / b) := by
    rw [← eqn]
    exact ((goldenRatio_irrational.mul_natCast ha.ne').add_natCast b).div_natCast hb.ne'
  have h := different conj irr ((a * j : ℕ) : ℤ) ((b * k : ℕ) : ℤ) (by positivity)
  unfold beattySeq at h
  push_cast at h
  rw [show (a : ℝ) * j * (x / a) = j * x by field_simp,
      show (b : ℝ) * k * (x * goldenRatio / b) = k * (x * goldenRatio) by field_simp] at h
  simpa only [T, pow_succ] using h

private lemma one_lt_goldenRatio_pow {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) < goldenRatio ^ m :=
  one_lt_pow₀ one_lt_goldenRatio (by omega)

private lemma T_strictMono {m : ℕ} (hm : 1 ≤ m) : StrictMono (T m) := by
  intro a b hab
  have hba : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have hphi : (1 : ℝ) < goldenRatio ^ m := one_lt_goldenRatio_pow hm
  have hlt : (a : ℝ) * goldenRatio ^ m + 1 < (b : ℝ) * goldenRatio ^ m := by nlinarith
  have hle : (T m a : ℝ) + 1 < (b : ℝ) * goldenRatio ^ m := by
    have hfl : (T m a : ℝ) ≤ (a : ℝ) * goldenRatio ^ m := Int.floor_le _
    linarith
  have hstep : T m a + 1 ≤ T m b := by
    change T m a + 1 ≤ ⌊(b : ℝ) * goldenRatio ^ m⌋
    rw [Int.le_floor]
    exact_mod_cast hle.le
  omega

private lemma T_pos {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : (1 : ℤ) ≤ T m k := by
  rw [T, Int.le_floor]
  push_cast
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hphi : (1 : ℝ) < goldenRatio ^ m := one_lt_goldenRatio_pow hm
  nlinarith

private lemma T_even_lt_odd_iff {n j k : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    T (2 * n) k < T (2 * n - 1) j ↔ (k : ℝ) * goldenRatio < (j : ℝ) := by
  set t := 2 * n - 1
  have h2n : 2 * n = t + 1 := by omega
  have hpow : (0 : ℝ) < goldenRatio ^ t := pow_pos goldenRatio_pos t
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hmul : (j : ℝ) * goldenRatio ^ t ≤ (k : ℝ) * goldenRatio ^ (2 * n) := by
      rw [h2n, pow_succ]
      nlinarith
    have hle : T t j ≤ T (2 * n) k := Int.floor_mono hmul
    omega
  · intro hlt
    have hmul : (k : ℝ) * goldenRatio ^ (2 * n) ≤ (j : ℝ) * goldenRatio ^ t := by
      rw [h2n, pow_succ]
      nlinarith
    have hle : T (2 * n) k ≤ T t j := Int.floor_mono hmul
    have hne : T t j ≠ T (2 * n) k := disjoint_rows n hn j k hj hk
    omega

private lemma T_odd_lt_even_iff {n j k : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    T (2 * n - 1) j < T (2 * n) k ↔ (j : ℝ) < (k : ℝ) * goldenRatio := by
  set t := 2 * n - 1
  have h2n : 2 * n = t + 1 := by omega
  have hpow : (0 : ℝ) < goldenRatio ^ t := pow_pos goldenRatio_pos t
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hmul : (k : ℝ) * goldenRatio ^ (2 * n) ≤ (j : ℝ) * goldenRatio ^ t := by
      rw [h2n, pow_succ]
      nlinarith
    have hle : T (2 * n) k ≤ T t j := Int.floor_mono hmul
    omega
  · intro hlt
    have hmul : (j : ℝ) * goldenRatio ^ t ≤ (k : ℝ) * goldenRatio ^ (2 * n) := by
      rw [h2n, pow_succ]
      nlinarith
    have hle : T t j ≤ T (2 * n) k := Int.floor_mono hmul
    have hne : T t j ≠ T (2 * n) k := disjoint_rows n hn j k hj hk
    omega

private lemma jointSet_le_finite (n : ℕ) (hn : 1 ≤ n) (x : ℤ) :
    ({y ∈ jointSet n | y ≤ x}).Finite := by
  apply (Set.finite_Icc (1 : ℤ) x).subset
  rintro y ⟨hy, hle⟩
  refine ⟨?_, hle⟩
  rcases hy with ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
  · exact T_pos (by omega) hj
  · exact T_pos (by omega) hk

private lemma ncard_Icc_nat (N : ℕ) : ({k : ℕ | 1 ≤ k ∧ k ≤ N}).ncard = N := by
  have hset : ({k : ℕ | 1 ≤ k ∧ k ≤ N} : Set ℕ) = ((Finset.Icc 1 N : Finset ℕ) : Set ℕ) := by
    ext k
    simp
  rw [hset, Set.ncard_coe_finset, Nat.card_Icc]
  omega

private lemma ncard_jointSet_le_split (n : ℕ) (hn : 1 ≤ n) (x : ℤ) :
    ({y ∈ jointSet n | y ≤ x}).ncard =
      ({j : ℕ | 1 ≤ j ∧ T (2 * n - 1) j ≤ x}).ncard +
      ({k : ℕ | 1 ≤ k ∧ T (2 * n) k ≤ x}).ncard := by
  set S1 : Set ℤ := T (2 * n - 1) '' {j : ℕ | 1 ≤ j ∧ T (2 * n - 1) j ≤ x}
  set S2 : Set ℤ := T (2 * n) '' {k : ℕ | 1 ≤ k ∧ T (2 * n) k ≤ x}
  have hunion : {y ∈ jointSet n | y ≤ x} = S1 ∪ S2 := by
    ext y
    simp only [Set.mem_ofPred_eq, jointSet, Set.mem_union, S1, S2, Set.mem_image]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩, hle⟩
      · exact Or.inl ⟨j, ⟨hj, hle⟩, rfl⟩
      · exact Or.inr ⟨k, ⟨hk, hle⟩, rfl⟩
    · rintro (⟨j, ⟨hj, hle⟩, rfl⟩ | ⟨k, ⟨hk, hle⟩, rfl⟩)
      · exact ⟨Or.inl ⟨j, hj, rfl⟩, hle⟩
      · exact ⟨Or.inr ⟨k, hk, rfl⟩, hle⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Set.disjoint_left]
    rintro y ⟨j, ⟨hj, _⟩, rfl⟩ ⟨k, ⟨hk, _⟩, hEq⟩
    exact disjoint_rows n hn j k hj hk hEq.symm
  have hfin : (S1 ∪ S2).Finite := hunion ▸ jointSet_le_finite n hn x
  have hfin1 : S1.Finite := hfin.subset Set.subset_union_left
  have hfin2 : S2.Finite := hfin.subset Set.subset_union_right
  have hinj1 : Function.Injective (fun j : ℕ => T (2 * n - 1) j) :=
    (T_strictMono (by omega)).injective
  have hinj2 : Function.Injective (fun k : ℕ => T (2 * n) k) :=
    (T_strictMono (by omega)).injective
  rw [hunion, Set.ncard_union_eq hdisj hfin1 hfin2,
    Set.ncard_image_of_injective _ hinj1, Set.ncard_image_of_injective _ hinj2]

private lemma rank_row_odd (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : 1 ≤ j) :
    rankIn n (T (2 * n - 1) j) = T 1 j := by
  unfold rankIn
  rw [ncard_jointSet_le_split n hn]
  have hset1 : {j' : ℕ | 1 ≤ j' ∧ T (2 * n - 1) j' ≤ T (2 * n - 1) j} =
      {j' : ℕ | 1 ≤ j' ∧ j' ≤ j} := by
    ext j'
    have hmono : StrictMono (T (2 * n - 1)) := T_strictMono (by omega)
    simp only [Set.mem_ofPred_eq, hmono.le_iff_le]
  have hset2 : {k : ℕ | 1 ≤ k ∧ T (2 * n) k ≤ T (2 * n - 1) j} =
      {k : ℕ | 1 ≤ k ∧ k ≤ ⌊(j : ℝ) / goldenRatio⌋₊} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hk, hle⟩
      have hne : T (2 * n - 1) j ≠ T (2 * n) k := disjoint_rows n hn j k hj hk
      have hlt : T (2 * n) k < T (2 * n - 1) j := lt_of_le_of_ne hle hne.symm
      have hr : (k : ℝ) * goldenRatio < (j : ℝ) := (T_even_lt_odd_iff hn hj hk).mp hlt
      have hdiv : (k : ℝ) ≤ (j : ℝ) / goldenRatio :=
        (le_div_iff₀ goldenRatio_pos).mpr hr.le
      exact ⟨hk, Nat.le_floor hdiv⟩
    · rintro ⟨hk, hle⟩
      have hdiv : (k : ℝ) ≤ (j : ℝ) / goldenRatio :=
        le_trans (by exact_mod_cast hle) (Nat.floor_le (by positivity))
      have hmul : (k : ℝ) * goldenRatio ≤ (j : ℝ) :=
        (le_div_iff₀ goldenRatio_pos).mp hdiv
      have hne_real : (k : ℝ) * goldenRatio ≠ (j : ℝ) := by
        intro heq
        have hirr : Irrational ((k : ℝ) * goldenRatio) :=
          goldenRatio_irrational.natCast_mul (by omega)
        exact hirr ⟨j, by simpa using heq.symm⟩
      have hlt : (k : ℝ) * goldenRatio < (j : ℝ) := lt_of_le_of_ne hmul hne_real
      exact ⟨hk, ((T_even_lt_odd_iff hn hj hk).mpr hlt).le⟩
  rw [hset1, hset2, ncard_Icc_nat, ncard_Icc_nat]
  have hphi_eq : (1 : ℝ) + 1 / goldenRatio = goldenRatio := by
    have hne : goldenRatio ≠ 0 := goldenRatio_pos.ne'
    apply mul_right_cancel₀ hne
    rw [add_mul, one_mul, div_mul_cancel₀ _ hne, ← sq, goldenRatio_sq]
  have hfl_eq : (⌊(j : ℝ) / goldenRatio⌋₊ : ℤ) = ⌊(j : ℝ) / goldenRatio⌋ :=
    Int.natCast_floor_eq_floor (by positivity)
  push_cast
  rw [hfl_eq, T, pow_one]
  calc
    (j : ℤ) + ⌊(j : ℝ) / goldenRatio⌋
        = ⌊(j : ℝ) / goldenRatio + (j : ℤ)⌋ := by rw [Int.floor_add_intCast]; ring
    _ = ⌊(j : ℝ) * goldenRatio⌋ := by
          congr 1
          calc
            (j : ℝ) / goldenRatio + ((j : ℤ) : ℝ) = (j : ℝ) * (1 + 1 / goldenRatio) := by
              push_cast; ring
            _ = (j : ℝ) * goldenRatio := by rw [hphi_eq]

private lemma rank_row_even (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    rankIn n (T (2 * n) k) = T 2 k := by
  unfold rankIn
  rw [ncard_jointSet_le_split n hn]
  have hset2 : {k' : ℕ | 1 ≤ k' ∧ T (2 * n) k' ≤ T (2 * n) k} =
      {k' : ℕ | 1 ≤ k' ∧ k' ≤ k} := by
    ext k'
    have hmono : StrictMono (T (2 * n)) := T_strictMono (by omega)
    simp only [Set.mem_ofPred_eq, hmono.le_iff_le]
  have hset1 : {j : ℕ | 1 ≤ j ∧ T (2 * n - 1) j ≤ T (2 * n) k} =
      {j : ℕ | 1 ≤ j ∧ j ≤ ⌊(k : ℝ) * goldenRatio⌋₊} := by
    ext j
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hj, hle⟩
      have hne : T (2 * n - 1) j ≠ T (2 * n) k := disjoint_rows n hn j k hj hk
      have hlt : T (2 * n - 1) j < T (2 * n) k := lt_of_le_of_ne hle hne
      have hr : (j : ℝ) < (k : ℝ) * goldenRatio := (T_odd_lt_even_iff hn hj hk).mp hlt
      exact ⟨hj, Nat.le_floor hr.le⟩
    · rintro ⟨hj, hle⟩
      have hr : (j : ℝ) ≤ (k : ℝ) * goldenRatio :=
        le_trans (by exact_mod_cast hle) (Nat.floor_le (by positivity))
      have hne_real : (j : ℝ) ≠ (k : ℝ) * goldenRatio := by
        intro heq
        have hirr : Irrational ((k : ℝ) * goldenRatio) :=
          goldenRatio_irrational.natCast_mul (by omega)
        exact hirr ⟨j, by simpa using heq⟩
      have hlt : (j : ℝ) < (k : ℝ) * goldenRatio := lt_of_le_of_ne hr hne_real
      exact ⟨hj, ((T_odd_lt_even_iff hn hj hk).mpr hlt).le⟩
  rw [hset1, hset2, ncard_Icc_nat, ncard_Icc_nat]
  have hfl_eq : (⌊(k : ℝ) * goldenRatio⌋₊ : ℤ) = ⌊(k : ℝ) * goldenRatio⌋ :=
    Int.natCast_floor_eq_floor (by positivity)
  push_cast
  rw [hfl_eq, T]
  calc
    ⌊(k : ℝ) * goldenRatio⌋ + (k : ℤ)
        = ⌊(k : ℝ) * goldenRatio + (k : ℤ)⌋ := by rw [Int.floor_add_intCast]
    _ = ⌊(k : ℝ) * goldenRatio ^ 2⌋ := by
          congr 1
          rw [goldenRatio_sq]
          push_cast
          ring

private lemma rank_strictMono (n : ℕ) (hn : 1 ≤ n) :
    ∀ x ∈ jointSet n, ∀ y ∈ jointSet n, x < y ↔ rankIn n x < rankIn n y := by
  have hlt_imp : ∀ x ∈ jointSet n, ∀ y ∈ jointSet n, x < y → rankIn n x < rankIn n y := by
    intro x _ y hy hxy
    unfold rankIn
    have hss : {z ∈ jointSet n | z ≤ x} ⊂ {z ∈ jointSet n | z ≤ y} := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨fun z hz => ⟨hz.1, hz.2.trans hxy.le⟩, ?_⟩
      intro heq
      have hy_mem : y ∈ {z ∈ jointSet n | z ≤ y} := ⟨hy, le_refl y⟩
      rw [← heq] at hy_mem
      have hyx : y ≤ x := hy_mem.2
      omega
    exact_mod_cast Set.ncard_lt_ncard hss (jointSet_le_finite n hn y)
  intro x hx y hy
  constructor
  · exact hlt_imp x hx y hy
  · intro hr
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hxy
    · exact absurd hr (lt_irrefl _)
    · exact absurd (hlt_imp y hy x hx hyx) (lt_asymm hr)

private lemma wythoff_partition (m : ℤ) (hm : 1 ≤ m) :
    (∃ j : ℕ, 1 ≤ j ∧ T 1 j = m) ∨ (∃ k : ℕ, 1 ≤ k ∧ T 2 k = m) := by
  have hconj : goldenRatio.HolderConjugate (goldenRatio ^ 2) := by
    apply holderConjugate_iff.mpr
    refine ⟨one_lt_goldenRatio, ?_⟩
    have hne : goldenRatio ^ 2 ≠ 0 := pow_ne_zero 2 goldenRatio_pos.ne'
    apply mul_right_cancel₀ hne
    have h1 : goldenRatio⁻¹ * goldenRatio ^ 2 = goldenRatio := by
      rw [sq, inv_mul_cancel_left₀ goldenRatio_pos.ne']
    have h2 : (goldenRatio ^ 2)⁻¹ * goldenRatio ^ 2 = 1 := inv_mul_cancel₀ hne
    rw [add_mul, h1, h2, one_mul, goldenRatio_sq]
  have hirr : Irrational (goldenRatio ^ 2) := by
    rw [goldenRatio_sq]
    simpa using goldenRatio_irrational.add_ratCast 1
  by_cases h1 : m ∈ {beattySeq goldenRatio i | i}
  · rcases h1 with ⟨i, hi⟩
    have hipos : 0 < i := by
      by_contra hle
      push Not at hle
      have hmul : (i : ℝ) * goldenRatio ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) goldenRatio_pos.le
      have hfl : beattySeq goldenRatio i ≤ 0 :=
        Int.floor_le_iff.mpr (by push_cast; linarith)
      omega
    refine Or.inl ⟨i.toNat, by omega, ?_⟩
    rw [T, pow_one]
    have hcast : ((i.toNat : ℕ) : ℝ) = (i : ℝ) := by
      have : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast]
    exact hi
  · have h2 : m ∈ {beattySeq' (goldenRatio ^ 2) k | k} := by
      rw [← compl_beattySeq hconj]
      exact h1
    rcases h2 with ⟨k, hk⟩
    have hkpos : 0 < k := by
      by_contra hle
      push Not at hle
      have hmul : (k : ℝ) * goldenRatio ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) (by positivity)
      have hle0 : beattySeq' (goldenRatio ^ 2) k ≤ 0 := by
        unfold beattySeq'
        have : ⌈(k : ℝ) * goldenRatio ^ 2⌉ ≤ 0 := Int.ceil_le.mpr (by exact_mod_cast hmul)
        omega
      omega
    have hmem : m ∈ {beattySeq' (goldenRatio ^ 2) k | k > 0} := ⟨k, hkpos, hk⟩
    rw [hirr.beattySeq'_pos_eq] at hmem
    rcases hmem with ⟨j, hjpos, hj⟩
    refine Or.inr ⟨j.toNat, by omega, ?_⟩
    rw [T]
    have hcast : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by
      have : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast]
    exact hj

private lemma rank_order_bijection (n : ℕ) (hn : 1 ≤ n) :
    (∀ x ∈ jointSet n, ∀ y ∈ jointSet n, x < y ↔ rankIn n x < rankIn n y) ∧
    (∀ m : ℤ, 1 ≤ m → ∃! x : ℤ, x ∈ jointSet n ∧ rankIn n x = m) := by
  refine ⟨rank_strictMono n hn, ?_⟩
  intro m hm
  have hex : ∃ x : ℤ, x ∈ jointSet n ∧ rankIn n x = m := by
    rcases wythoff_partition m hm with ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
    · exact ⟨T (2 * n - 1) j, Or.inl ⟨j, hj, rfl⟩, rank_row_odd n hn j hj⟩
    · exact ⟨T (2 * n) k, Or.inr ⟨k, hk, rfl⟩, rank_row_even n hn k hk⟩
  rcases hex with ⟨x, hx, hrx⟩
  refine ⟨x, ⟨hx, hrx⟩, ?_⟩
  rintro y ⟨hy, hry⟩
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have := (rank_strictMono n hn y hy x hx).mp hyx
    omega
  · rfl
  · have := (rank_strictMono n hn x hx y hy).mp hxy
    omega

private lemma fib_decomp (n k : ℕ) (hn : 1 ≤ n) :
    T n k = (k : ℤ) * (Nat.fib (n - 1) : ℤ) + ⌊(k : ℝ) * goldenRatio * (Nat.fib n : ℝ)⌋ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hfib : goldenRatio * (Nat.fib (m + 1) : ℝ) + (Nat.fib m : ℝ) = goldenRatio ^ (m + 1) := by
    simpa [pow_succ] using goldenRatio_mul_fib_succ_add_fib m
  rw [T, show m + 1 - 1 = m by omega]
  calc
    ⌊(k : ℝ) * goldenRatio ^ (m + 1)⌋
        = ⌊(k : ℝ) * goldenRatio * (Nat.fib (m + 1) : ℝ) +
            (((k : ℤ) * (Nat.fib m : ℤ) : ℤ) : ℝ)⌋ := by
          congr 1
          rw [← hfib]
          push_cast
          ring
    _ = ⌊(k : ℝ) * goldenRatio * (Nat.fib (m + 1) : ℝ)⌋ + (k : ℤ) * (Nat.fib m : ℤ) :=
          Int.floor_add_intCast _ _
    _ = (k : ℤ) * (Nat.fib m : ℤ) + ⌊(k : ℝ) * goldenRatio * (Nat.fib (m + 1) : ℝ)⌋ := by
          ring

end A128440C2

theorem OMA.solution : type_of% @OMA.S_oeis_a128440_c2.main :=
  ⟨A128440C2.disjoint_rows,
   fun n hn => ⟨A128440C2.rank_row_odd n hn, A128440C2.rank_row_even n hn⟩,
   A128440C2.rank_order_bijection,
   A128440C2.fib_decomp⟩
