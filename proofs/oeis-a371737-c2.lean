import OMAStatements.S_oeis_a371737_c2

/-!
# Proof of `oeis-a371737-c2`

- Part 1 (`witness`, `conj1`, `support_iff`): Both `0 < a n` and `¬ InA327782 n` are equivalent
  to `∃ s k, n = s * k ∧ 2 ≤ k ∧ 2 * k ≤ s + 1`, adapted from `proofs/oeis-a371737.lean`
  (`@CydeWeys` PR 66138; shortened on main by `@Pascallisch` PR 192396 and `@cenyejinxi`
  PR 433927).
- Part 2 (`bacher_eq_sum`, `bacher_77`): Proves that the unrestricted Bacher quadruple count
  `bacher n` equals the computable finite sum `bacherComp n` over `(w, x) ∈ [0..n]^2` with
  `w * x < n` and divisors `y ∣ (n - w * x)` satisfying `max w x < y` and `max w x < (n - w*x)/y`,
  then evaluates `bacherComp 77 = 54` and `∑ d ∈ (77 : ℕ).divisors, d = 96` by `decide`.
- Part 3 (`counterexample_77`, `not_conj2`): Since every divisor factorization `77 = s * k` with
  `k ≥ 2` violates `2 * k ≤ s + 1`, we get `a 77 = 0` and `InA327782 77`, whereas
  `2 * (54 - 96) + 77 + 1 = -6 < 0` gives `InA368459 77`, refuting Conjecture (2).

Credit: `@pankajarm`; extending `oeis-a371737` by `@esracummings31-blip` (statement, PR 25026),
`@CydeWeys` (first proof, PR 66138), `@Pascallisch` (PR 192396), and `@cenyejinxi` (PR 433927,
current proof on main).
-/

namespace A371737C2

open Finset OMA.S_oeis_a371737_c2

private lemma witness {s k : ℕ} (hk : 2 ≤ k) (hs : 2 * k ≤ s + 1) :
    (∃ y ∈ strictPartitions (s * k), Quanimous y) ∧ ¬ InA327782 (s * k) := by
  let f : ℕ → Finset ℕ := fun i => ({i, s - i} : Finset ℕ).erase 0
  have hmem : ∀ i x, x ∈ f i ↔ x ≠ 0 ∧ (x = i ∨ x = s - i) := by simp [f]
  have hdisj : (range k : Set ℕ).PairwiseDisjoint f := fun i hi j hj h =>
    disjoint_left.2 fun x hx hx' => by
      simp only [coe_range, Set.mem_Iio, hmem] at hi hj hx hx'
      omega
  have hsum : ∀ i ∈ range k, ∑ x ∈ f i, x = s := fun i hi => by
    rw [mem_range] at hi
    simp only [f]
    rw [sum_erase, sum_pair] <;> omega
  have hle : ∀ x ∈ (range k).biUnion f, 0 < x ∧ x ≤ s := fun x hx => by
    obtain ⟨i, hi, h⟩ := mem_biUnion.1 hx
    rw [hmem] at h
    rw [mem_range] at hi
    omega
  have hne : ∀ i ∈ range k, (f i).Nonempty := fun i hi => by
    refine ⟨s - i, (hmem _ _).2 ?_⟩
    rw [mem_range] at hi
    omega
  have hinj : Set.InjOn f (range k) := fun i hi j hj h => by_contra fun hij => by
    have : Disjoint (f i) (f j) := hdisj hi hj hij
    rw [h, disjoint_self] at this
    exact (hne j hj).ne_empty this
  have hy : ∑ x ∈ (range k).biUnion f, x = s * k := by
    rw [sum_biUnion hdisj, sum_const_nat hsum, card_range, mul_comm]
  have h1 : 1 ∈ (range k).biUnion f :=
    mem_biUnion.2 ⟨1, mem_range.2 hk, (hmem _ _).2 (by omega)⟩
  have h0 : s ∈ (range k).biUnion f :=
    mem_biUnion.2 ⟨0, mem_range.2 (by omega), (hmem _ _).2 (by omega)⟩
  have hsub : (range k).biUnion f ⊆ Icc 1 (s * k) := fun x hx =>
    mem_Icc.2 ⟨(hle x hx).1, (hle x hx).2.trans (Nat.le_mul_of_pos_right s (by omega))⟩
  refine ⟨⟨_, mem_filter.2 ⟨mem_powerset.2 hsub, hy⟩, (range k).image f, ?_,
      forall_mem_image.2 hne, ?_, image_biUnion, s, forall_mem_image.2 hsum⟩,
    fun h => h.2 ⟨_, one_lt_card.2 ⟨1, h1, s, h0, by omega⟩, fun x hx => (hle x hx).1, hy,
      s, h0, fun x hx => (hle x hx).2, dvd_mul_right ..⟩⟩
  · rwa [card_image_of_injOn hinj, card_range]
  · simp only [forall_mem_image]
    exact fun i hi j hj h => hdisj hi hj (ne_of_apply_ne f h)

private lemma conj1 : ∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ InA327782 n) := by
  intro n hn
  simp only [a, card_eq_zero, filter_eq_empty_iff]
  refine ⟨fun h => by_contra fun hA => ?_, fun hA y hy ⟨B, hB, hne, hd, hu, s, hs⟩ => ?_⟩
  · obtain ⟨T, h2, hpos, hsum, L, hL, hmax, k, rfl⟩ := not_not.1 (mt (And.intro hn) hA)
    have hL0 := hpos L hL
    obtain ⟨x, hx, hxL⟩ := exists_mem_ne h2 L
    have hlt : L < L * k :=
      hsum ▸ single_lt_sum (f := id) hxL hL hx (hpos x hx) fun _ _ _ => Nat.zero_le _
    have hk : L * (2 * k) ≤ L * (L + 1) := by
      have h3 := sum_range_id_mul_two (L + 1)
      have h4 := sum_le_sum_of_subset (f := id) (show T ⊆ range (L + 1) from
        fun x hx => mem_range.2 (Nat.lt_succ_of_le (hmax x hx)))
      rw [Nat.add_sub_cancel] at h3
      simp only [id] at hsum h4
      linarith
    obtain ⟨y, hy, hq⟩ := (witness (Nat.lt_of_mul_lt_mul_left (a := L) (by rwa [mul_one]))
      (Nat.le_of_mul_le_mul_left hk hL0)).1
    exact h hy hq
  · obtain ⟨hy, rfl⟩ := mem_filter.1 hy
    have h2 : ∑ b ∈ B, 2 ≤ ∑ b ∈ B, (#b + if {s} = b then 1 else 0) := sum_le_sum fun b hb => by
      have := (hne b hb).card_pos
      split_ifs with h
      · omega
      · by_contra
        obtain ⟨x, rfl⟩ := card_eq_one.1 (show #b = 1 by omega)
        exact h (by simp [← hs _ hb])
    have hys : y ⊆ Ioc 0 s := fun x hx => by
      refine mem_Ioc.2 ⟨(mem_Icc.1 (mem_powerset.1 hy hx)).1, ?_⟩
      rw [← hu] at hx
      obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 hx
      exact (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxb).trans_eq (hs b hb)
    have hc : #y = ∑ b ∈ B, #b := hu ▸ card_biUnion hd
    rw [sum_add_distrib, sum_ite_eq, ← hc, sum_const, smul_eq_mul] at h2
    have := card_le_card hys
    rw [Nat.card_Ioc] at this
    have hn' : y.sum id = s * #B := by
      rw [← hu]
      exact (sum_biUnion hd).trans ((sum_const_nat hs).trans (mul_comm ..))
    exact (witness hB (by split_ifs at h2 <;> omega)).2 (hn' ▸ hA)

private lemma support_iff (n : ℕ) (hn : 1 ≤ n) :
    0 < a n ↔ ∃ s k : ℕ, n = s * k ∧ 2 ≤ k ∧ 2 * k ≤ s + 1 := by
  constructor
  · intro hpos
    have hne : a n ≠ 0 := by omega
    have hnotA : ¬ InA327782 n := (conj1 n hn).not.mp hne
    obtain ⟨T, h2, hposT, hsum, L, hL, hmax, k, rfl⟩ := not_not.1 (mt (And.intro hn) hnotA)
    have hL0 := hposT L hL
    obtain ⟨x, hx, hxL⟩ := exists_mem_ne h2 L
    have hlt : L < L * k :=
      hsum ▸ single_lt_sum (f := id) hxL hL hx (hposT x hx) fun _ _ _ => Nat.zero_le _
    have hk : L * (2 * k) ≤ L * (L + 1) := by
      have h3 := sum_range_id_mul_two (L + 1)
      have h4 := sum_le_sum_of_subset (f := id) (show T ⊆ range (L + 1) from
        fun x hx => mem_range.2 (Nat.lt_succ_of_le (hmax x hx)))
      rw [Nat.add_sub_cancel] at h3
      simp only [id] at hsum h4
      linarith
    exact ⟨L, k, rfl, Nat.lt_of_mul_lt_mul_left (a := L) (by rwa [mul_one]),
      Nat.le_of_mul_le_mul_left hk hL0⟩
  · rintro ⟨s, k, rfl, hk, hs⟩
    have hnotA := (witness hk hs).2
    have hne : a (s * k) ≠ 0 := (conj1 (s * k) hn).not.mpr hnotA
    omega

private def bacherComp (n B : ℕ) : ℕ :=
  ((range B ×ˢ range B).filter (fun p => p.1 * p.2 < n)).sum fun p =>
    let m := max p.1 p.2
    let rem := n - p.1 * p.2
    (rem.divisors.filter (fun y => m < y ∧ m < rem / y)).card

private lemma bacher_eq_comp (n B : ℕ) (hB : n < (B + 1) * (B + 1)) :
    bacher n = bacherComp n B := by
  unfold bacher bacherComp
  set P : Finset (ℕ × ℕ) :=
    (range B ×ˢ range B).filter (fun p => p.1 * p.2 < n)
  set F : Finset (ℕ × ℕ × ℕ × ℕ) :=
    P.biUnion fun p =>
      ((n - p.1 * p.2).divisors.filter (fun y => max p.1 p.2 < y ∧ max p.1 p.2 < (n - p.1 * p.2) / y)).image
        fun y => (p.1, p.2, y, (n - p.1 * p.2) / y)
  have hset :
      {q : ℕ × ℕ × ℕ × ℕ |
        q.1 * q.2.1 + q.2.2.1 * q.2.2.2 = n ∧ max q.1 q.2.1 < min q.2.2.1 q.2.2.2} =
      (F : Set (ℕ × ℕ × ℕ × ℕ)) := by
    ext ⟨w, x, y, z⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, F, P, mem_biUnion, mem_image, mem_filter,
      mem_product, mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨hsum, hlt⟩
      have hy_pos : 0 < y := by omega
      have hz_pos : 0 < z := by omega
      have hyz_pos : 0 < y * z := Nat.mul_pos hy_pos hz_pos
      have hwx_lt : w * x < n := by omega
      have hsq : (max w x + 1) * (max w x + 1) ≤ n := by
        have h1 : max w x + 1 ≤ y := by omega
        have h2 : max w x + 1 ≤ z := by omega
        have h3 : (max w x + 1) * (max w x + 1) ≤ y * z := Nat.mul_le_mul h1 h2
        omega
      have hmax_lt : max w x < B := by
        by_contra hge
        have h1 : B + 1 ≤ max w x + 1 := by omega
        have h2 : (B + 1) * (B + 1) ≤ (max w x + 1) * (max w x + 1) := Nat.mul_le_mul h1 h1
        omega
      have hw_lt : w < B := by omega
      have hx_lt : x < B := by omega
      have hrem : n - w * x = y * z := by omega
      refine ⟨(w, x), ⟨⟨hw_lt, hx_lt⟩, hwx_lt⟩, y, ⟨⟨⟨z, hrem⟩, ?_⟩, ?_, ?_⟩, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only
        rw [hrem, Nat.mul_div_cancel_left z hy_pos]
        omega
      · dsimp only
        rw [hrem, Nat.mul_div_cancel_left z hy_pos]
    · rintro ⟨⟨w', x'⟩, ⟨⟨_, _⟩, hwx_lt⟩, y', ⟨⟨hdvd, _⟩, hy1, hy2⟩, heq⟩
      obtain ⟨hw', hx', hy', hz'⟩ : w' = w ∧ x' = x ∧ y' = y ∧ (n - w' * x') / y' = z := by
        simpa [Prod.mk.injEq] using heq
      subst hw' hx' hy' hz'
      have hmul : y' * ((n - w' * x') / y') = n - w' * x' := Nat.mul_div_cancel' hdvd
      dsimp only at hwx_lt hy1 hy2
      refine ⟨by omega, by omega⟩
  rw [hset, Set.ncard_coe_finset]
  rw [card_biUnion]
  · apply sum_congr rfl
    intro p _
    rw [card_image_of_injective]
    intro y1 y2 h
    exact (by simpa [Prod.mk.injEq] using h : y1 = y2 ∧ _).1
  · intro p1 _ p2 _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro q hq1 hq2
    obtain ⟨y1, _, rfl⟩ := mem_image.mp hq1
    obtain ⟨y2, _, hqeq⟩ := mem_image.mp hq2
    have hp : p1 = p2 := by
      rcases p1 with ⟨a1, b1⟩
      rcases p2 with ⟨a2, b2⟩
      simp only [Prod.mk.injEq] at hqeq ⊢
      exact ⟨hqeq.1.symm, hqeq.2.1.symm⟩
    exact hne hp

private lemma bacher_77 : bacher 77 = 54 := by
  rw [bacher_eq_comp 77 8 (by omega)]
  decide

private lemma counterexample_77 :
    a 77 = 0 ∧ InA327782 77 ∧ bacher 77 = 54 ∧ InA368459 77 := by
  have hno : ¬ ∃ s k : ℕ, 77 = s * k ∧ 2 ≤ k ∧ 2 * k ≤ s + 1 := by
    rintro ⟨s, k, hsk, hk, h2k⟩
    have hdiv : k ∣ 77 := ⟨s, by linarith⟩
    have hk_mem : k ∈ (77 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdiv, by omega⟩
    have h77 : (77 : ℕ).divisors = {1, 7, 11, 77} := by decide
    rw [h77] at hk_mem
    simp only [mem_insert, mem_singleton] at hk_mem
    rcases hk_mem with rfl | rfl | rfl | rfl <;> omega
  have ha0 : a 77 = 0 := by
    by_contra hne
    exact hno ((support_iff 77 (by omega)).mp (by omega))
  have hA327 : InA327782 77 := (conj1 77 (by omega)).mp ha0
  have hb77 : bacher 77 = 54 := bacher_77
  have hsig77 : ∑ d ∈ (77 : ℕ).divisors, d = 96 := by decide
  have hA368 : InA368459 77 := by
    unfold InA368459
    rw [hb77, hsig77]
    norm_num
  exact ⟨ha0, hA327, hb77, hA368⟩

private lemma not_conj2 : ¬ ∀ n : ℕ, 1 ≤ n → (0 < a n ↔ InA368459 n) := by
  intro h
  obtain ⟨ha0, _, _, h368⟩ := counterexample_77
  have hpos := (h 77 (by omega)).mpr h368
  omega

end A371737C2

theorem OMA.solution : type_of% @OMA.S_oeis_a371737_c2.main :=
  ⟨A371737C2.conj1, A371737C2.not_conj2, A371737C2.counterexample_77, A371737C2.support_iff⟩
