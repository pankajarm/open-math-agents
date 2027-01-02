import OMAStatements.S_oeis_a334996_c2

/-!
# Proof of `oeis-a334996-c2`

- Part 1 (`parent_main`): Parent length-partition proof for ordered factorizations, preserved
  from `proofs/oeis-a334996.lean` (`@nijv` PR 89756; shortened by `@Antamansid` PR 225665).
- Part 2 (`TBox_eq_T`): Explicit bijection between nonempty labeled multiset box distributions
  `f : Fin m → Multiset ℕ` summing to `(n.primeFactorsList : Multiset ℕ)` and ordered
  factorizations of `n` into `m` factors `≥ 2`, via `i ↦ (f i).prod` and `x ↦ x.primeFactorsList`.
- Part 3 (`perfectPartitions_eq_A002033`): MacMahon's theorem (1891). The recursive map
  `ofFactorization (d :: ds) = replicate (d - 1) 1 + (ofFactorization ds).map (· * d)` gives a
  bijection from ordered factorizations of `k + 1` into factors `≥ 2` onto perfect partitions of
  `k`. Surjectivity uses a minimal-sum argument showing that every non-`1` sub-multiset sum of
  a perfect partition `P` is divisible by `d = P.count 1 + 1`, reducing `P` to a perfect
  partition of `(k + 1) / d - 1`.
- Part 4 (`row_sum_genuine`): Immediate by rewriting `TBox = T` and `perfectPartitions = A002033`.

Credit: `@pankajarm`; extending `oeis-a334996` by `@max-otc` (statement, PR 72854),
`@nijv` (first proof, PR 89756), and `@Antamansid` (PR 225665, current proof on main).
-/

namespace A334996C2

open OMA.S_oeis_a334996_c2

private lemma prod_pos_of_ge_two {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons]
    have hx : 2 ≤ x := hl x (by simp)
    have hxs : 0 < xs.prod := ih (fun y hy => hl y (by simp [hy]))
    positivity

private lemma length_le_primeFactorsList_length {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) :
    l.length ≤ l.prod.primeFactorsList.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.prod_cons]
    have hx : 2 ≤ x := hl x (by simp)
    have hxs : ∀ y ∈ xs, 2 ≤ y := fun y hy => hl y (by simp [hy])
    have hxs_ne : xs.prod ≠ 0 := (prod_pos_of_ge_two hxs).ne'
    have hx_ne : x ≠ 0 := by omega
    have hperm := Nat.perm_primeFactorsList_mul hx_ne hxs_ne
    rw [hperm.length_eq, List.length_append]
    have hx_pf : 1 ≤ x.primeFactorsList.length := by
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
      have hmem : p ∈ x.primeFactorsList :=
        (Nat.mem_primeFactorsList hx_ne).mpr ⟨hp, hpdvd⟩
      exact List.length_pos_of_mem hmem
    have hih := ih hxs
    omega

private lemma mem_le_prod {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) {x : ℕ} (hx : x ∈ l) :
    x ≤ l.prod := by
  have hpos := prod_pos_of_ge_two hl
  exact Nat.le_of_dvd hpos (List.dvd_prod hx)

private lemma finite_fixed_len (n m : ℕ) :
    {l : List ℕ | l.length = m ∧ (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n}.Finite := by
  have hsub : {l : List ℕ | l.length = m ∧ (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n} ⊆
      {l : List ℕ | l.length = m ∧ ∀ x ∈ l, x < n + 1} := by
    intro l ⟨hlen, hge, hprod⟩
    refine ⟨hlen, fun x hx => ?_⟩
    have := mem_le_prod hge hx
    omega
  refine Set.Finite.subset ?_ hsub
  let f : ↑({l : List ℕ | l.length = m ∧ ∀ x ∈ l, x < n + 1}) → (Fin m → Fin (n + 1)) :=
    fun ⟨l, hlen, hlt⟩ i => ⟨l.get (i.cast hlen.symm), hlt _ (List.get_mem _ _)⟩
  have hfin : Finite ↑({l : List ℕ | l.length = m ∧ ∀ x ∈ l, x < n + 1}) := by
    refine Finite.of_injective f ?_
    intro ⟨l1, h1, _⟩ ⟨l2, h2, _⟩ heq
    apply Subtype.ext
    apply List.ext_get (h1.trans h2.symm)
    intro i hi1 hi2
    have h := congr_fun heq ⟨i, h1 ▸ hi1⟩
    exact congrArg Fin.val h
  exact Set.toFinite _

private lemma parent_main : ∀ n : ℕ, 1 < n →
    ∑ m ∈ Finset.range (n.primeFactorsList.length + 1), T n m = A002033 (n - 1) := by
  intro n hn
  unfold T A002033
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  let S : ℕ → Set (List ℕ) := fun m => {l : List ℕ | l.length = m ∧ (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n}
  have hunion : {l : List ℕ | (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n} =
      ⋃ m ∈ (Finset.range (n.primeFactorsList.length + 1) : Set ℕ), S m := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, S]
    constructor
    · intro ⟨hge, hprod⟩
      refine ⟨l.length, ?_, rfl, hge, hprod⟩
      have := length_le_primeFactorsList_length hge
      rw [hprod] at this
      omega
    · rintro ⟨m, _, _, hge, hprod⟩
      exact ⟨hge, hprod⟩
  rw [hunion]
  symm
  have hfinite (m : ℕ) : (S m).Finite := finite_fixed_len n m
  let t := Finset.range (n.primeFactorsList.length + 1)
  change (⋃ m ∈ (t : Set ℕ), S m).ncard = ∑ m ∈ t, (S m).ncard
  have hdisjoint : (t : Set ℕ).PairwiseDisjoint S := fun _ _ _ _ hne =>
    Set.disjoint_left.mpr fun _ h1 h2 => hne (h1.1.symm.trans h2.1)
  rw [t.finite_toSet.ncard_biUnion (fun m _ => hfinite m) hdisjoint]
  rw [finsum_mem_eq_finite_toFinset_sum (fun m => (S m).ncard) t.finite_toSet]
  simp

-- Box-distribution bijection

private lemma multiset_primeFactorsList_prod {M : Multiset ℕ} (hM : ∀ p ∈ M, Nat.Prime p) :
    (M.prod.primeFactorsList : Multiset ℕ) = M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp : Nat.Prime p := hM p (Multiset.mem_cons_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hM q (Multiset.mem_cons_of_mem hq)
    have hprod_ne : s.prod ≠ 0 := by
      intro hz
      have h0 : (0 : ℕ) ∈ s := Multiset.prod_eq_zero_iff.mp hz
      exact (hs 0 h0).ne_zero rfl
    rw [Multiset.prod_cons]
    have hperm : (p * s.prod).primeFactorsList.Perm (p.primeFactorsList ++ s.prod.primeFactorsList) :=
      Nat.perm_primeFactorsList_mul hp.ne_zero hprod_ne
    have hcoe : ((p * s.prod).primeFactorsList : Multiset ℕ) =
        (p.primeFactorsList : Multiset ℕ) + (s.prod.primeFactorsList : Multiset ℕ) := by
      change (Quot.mk _ (p * s.prod).primeFactorsList : Multiset ℕ) =
        Quot.mk _ (p.primeFactorsList ++ s.prod.primeFactorsList)
      exact Quotient.sound hperm
    rw [hcoe, Nat.primeFactorsList_prime hp, ih hs]
    simp

private lemma list_sum_primeFactorsList {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) :
    (l.map (fun x => (x.primeFactorsList : Multiset ℕ))).sum =
      (l.prod.primeFactorsList : Multiset ℕ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 2 ≤ x := hl x (by simp)
    have hxs : ∀ y ∈ xs, 2 ≤ y := fun y hy => hl y (by simp [hy])
    have hxs_ne : xs.prod ≠ 0 := (prod_pos_of_ge_two hxs).ne'
    have hperm := Nat.perm_primeFactorsList_mul (by omega : x ≠ 0) hxs_ne
    have hcoe : ((x * xs.prod).primeFactorsList : Multiset ℕ) =
        (x.primeFactorsList : Multiset ℕ) + (xs.prod.primeFactorsList : Multiset ℕ) := by
      change (Quot.mk _ (x * xs.prod).primeFactorsList : Multiset ℕ) =
        Quot.mk _ (x.primeFactorsList ++ xs.prod.primeFactorsList)
      exact Quotient.sound hperm
    simp only [List.map_cons, List.sum_cons, List.prod_cons, ih hxs, hcoe]

private lemma multiset_prod_ge_two {M : Multiset ℕ} (hne : M ≠ 0) (hM : ∀ p ∈ M, Nat.Prime p) :
    2 ≤ M.prod := by
  obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero hne
  have hp : 2 ≤ p := (hM p hp_mem).two_le
  have hs : 1 ≤ (M.erase p).prod := by
    have h0 : (M.erase p).prod ≠ 0 := by
      intro hz
      have hmem := Multiset.prod_eq_zero_iff.mp hz
      exact (hM 0 (Multiset.mem_of_mem_erase hmem)).ne_zero rfl
    omega
  rw [← Multiset.cons_erase hp_mem, Multiset.prod_cons]
  nlinarith

private lemma TBox_eq_T (n : ℕ) (hn : 1 < n) (m : ℕ) : TBox n m = T n m := by
  unfold TBox T
  set B : Set (Fin m → Multiset ℕ) :=
    {f | (∀ i : Fin m, f i ≠ 0) ∧ (∑ i : Fin m, f i) = (n.primeFactorsList : Multiset ℕ)}
  set F : Set (List ℕ) := {l | l.length = m ∧ (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n}
  let φ : (Fin m → Multiset ℕ) → List ℕ := fun f => List.ofFn (fun i => (f i).prod)
  have hmaps : Set.MapsTo φ B F := by
    intro f ⟨hne, hsum⟩
    have hprime : ∀ i : Fin m, ∀ p ∈ f i, Nat.Prime p := by
      intro i p hp
      have hmem : p ∈ ∑ j : Fin m, f j := by
        rw [Multiset.mem_sum]
        exact ⟨i, Finset.mem_univ i, hp⟩
      rw [hsum, Multiset.mem_coe] at hmem
      exact Nat.prime_of_mem_primeFactorsList hmem
    refine ⟨List.length_ofFn, ?_, ?_⟩
    · intro x hx
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      exact multiset_prod_ge_two (hne i) (hprime i)
    · rw [List.prod_ofFn]
      calc
        ∏ i : Fin m, (f i).prod = (∑ i : Fin m, f i).prod := by
          rw [Multiset.prod_sum]
        _ = (n.primeFactorsList : Multiset ℕ).prod := by rw [hsum]
        _ = n.primeFactorsList.prod := Multiset.prod_coe _
        _ = n := Nat.prod_primeFactorsList (by omega)
  have hinj : Set.InjOn φ B := by
    intro f1 ⟨_, hsum1⟩ f2 ⟨_, hsum2⟩ heq
    have hprime1 : ∀ i : Fin m, ∀ p ∈ f1 i, Nat.Prime p := by
      intro i p hp
      have hmem : p ∈ ∑ j : Fin m, f1 j := Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hp⟩
      rw [hsum1, Multiset.mem_coe] at hmem
      exact Nat.prime_of_mem_primeFactorsList hmem
    have hprime2 : ∀ i : Fin m, ∀ p ∈ f2 i, Nat.Prime p := by
      intro i p hp
      have hmem : p ∈ ∑ j : Fin m, f2 j := Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hp⟩
      rw [hsum2, Multiset.mem_coe] at hmem
      exact Nat.prime_of_mem_primeFactorsList hmem
    funext i
    have hprod_eq : (f1 i).prod = (f2 i).prod := by
      have hget := congrArg (fun l => l[i.val]?) heq
      simpa [φ] using hget
    rw [← multiset_primeFactorsList_prod (hprime1 i), ← multiset_primeFactorsList_prod (hprime2 i),
      hprod_eq]
  have hsurj : Set.SurjOn φ B F := by
    intro l ⟨hlen, hge, hprod⟩
    let f : Fin m → Multiset ℕ := fun i => ((l.get (i.cast hlen.symm)).primeFactorsList : Multiset ℕ)
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro i
      have hx : 2 ≤ l.get (i.cast hlen.symm) := hge _ (List.get_mem _ _)
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : l.get (i.cast hlen.symm) ≠ 1)
      have hmem : p ∈ (l.get (i.cast hlen.symm)).primeFactorsList :=
        (Nat.mem_primeFactorsList (by omega)).mpr ⟨hp, hpdvd⟩
      intro hz
      have : p ∈ (0 : Multiset ℕ) := by
        rw [← hz]
        exact Multiset.mem_coe.mpr hmem
      simp at this
    · have hlist : (List.ofFn f).sum = ∑ i : Fin m, f i := List.sum_ofFn
      rw [← hlist]
      have hmap : List.ofFn f = l.map (fun x => (x.primeFactorsList : Multiset ℕ)) := by
        apply List.ext_get
        · simp [hlen]
        · intro i hi1 hi2
          simp [f]
      rw [hmap, list_sum_primeFactorsList hge, hprod]
    · apply List.ext_get
      · simp [φ, hlen]
      · intro i hi1 hi2
        have hx : 2 ≤ l[i] := hge _ (List.getElem_mem hi2)
        simp only [φ, f, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast, Multiset.prod_coe]
        exact Nat.prod_primeFactorsList (by omega)
  exact Set.ncard_congr (fun a _ => φ a) (fun a ha => hmaps ha)
    (fun a b ha hb hab => hinj ha hb hab) (fun b hb => by
      obtain ⟨a, ha, rfl⟩ := hsurj hb
      exact ⟨a, ha, rfl⟩)

-- MacMahon's theorem for perfect partitions

private lemma replicate_le_of_le {a m n : ℕ} (h : m ≤ n) :
    Multiset.replicate m a ≤ Multiset.replicate n a := by
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : a = x <;> simp [Multiset.count_replicate, hx, h]

private def ofFactorization : List ℕ → Multiset ℕ
  | [] => 0
  | d :: ds => Multiset.replicate (d - 1) 1 + (ofFactorization ds).map (· * d)

private lemma multiset_eq_ones_add_filter (Q : Multiset ℕ) :
    Q = Multiset.replicate (Q.count 1) 1 + Q.filter (· ≠ 1) := by
  ext a
  by_cases ha : a = 1
  · subst ha
    simp
  · simp [ha, Ne.symm ha, Multiset.count_replicate]

private lemma multiset_sum_map_mul (M : Multiset ℕ) (d : ℕ) :
    (M.map (· * d)).sum = M.sum * d := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp [ih, add_mul]

private lemma multiset_sum_map_div {M : Multiset ℕ} {d : ℕ} (hd : ∀ x ∈ M, d ∣ x) :
    (M.map (· / d)).sum * d = M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : d ∣ a := hd a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, d ∣ x := fun x hx => hd x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul, Nat.div_mul_cancel ha, ih hs]

private lemma multiset_map_div_map_mul {M : Multiset ℕ} {d : ℕ} (hd : ∀ x ∈ M, d ∣ x) :
    (M.map (· / d)).map (· * d) = M := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id M]
  apply Multiset.map_congr rfl
  intro x hx
  exact Nat.div_mul_cancel (hd x hx)

private lemma multiset_map_mul_map_div (M : Multiset ℕ) {d : ℕ} (hd : 0 < d) :
    (M.map (· * d)).map (· / d) = M := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id M]
  apply Multiset.map_congr rfl
  intro x _
  exact Nat.mul_div_cancel x hd

private lemma isPerfect_step {m d : ℕ} {P : Multiset ℕ} (hd : 2 ≤ d)
    (hP : IsPerfectPartition m P) :
    IsPerfectPartition (d * (m + 1) - 1) (Multiset.replicate (d - 1) 1 + P.map (· * d)) := by
  rcases hP with ⟨hpos, hsum, huniq⟩
  set P' : Multiset ℕ := Multiset.replicate (d - 1) 1 + P.map (· * d)
  have hno1 : ∀ x ∈ P.map (· * d), x ≠ 1 := by
    intro x hx
    rw [Multiset.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hypos : 0 < y := hpos y hy
    nlinarith
  have hcount1 : P'.count 1 = d - 1 := by
    have h0 : (P.map (· * d)).count 1 = 0 :=
      Multiset.count_eq_zero.mpr (fun h => hno1 1 h rfl)
    simp [P', h0]
  have hfilt : P'.filter (· ≠ 1) = P.map (· * d) := by
    rw [Multiset.filter_add]
    have h1 : (Multiset.replicate (d - 1) 1).filter (· ≠ 1) = 0 := by
      simp [Multiset.filter_eq_nil, Multiset.mem_replicate]
    have h2 : (P.map (· * d)).filter (· ≠ 1) = P.map (· * d) :=
      Multiset.filter_eq_self.mpr hno1
    simp [h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx1 | hx2
    · rw [Multiset.mem_replicate] at hx1
      omega
    · rw [Multiset.mem_map] at hx2
      rcases hx2 with ⟨y, hy, rfl⟩
      have := hpos y hy
      positivity
  · simp only [P', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
      multiset_sum_map_mul, hsum]
    have : 1 ≤ d := by omega
    zify [this, show 1 ≤ d * (m + 1) by nlinarith]
    ring
  · intro r hr
    have hq_le : r / d ≤ m := by
      have hpos_dm : 1 ≤ d * (m + 1) := by nlinarith
      have hr_lt : r < d * (m + 1) := by omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith))
    have hrem_le : r % d ≤ d - 1 := by
      have := Nat.mod_lt r (by omega : 0 < d)
      omega
    obtain ⟨R0, ⟨hR0_le, hR0_sum⟩, hR0_uniq⟩ := huniq (r / d) hq_le
    refine ⟨Multiset.replicate (r % d) 1 + R0.map (· * d), ⟨?_, ?_⟩, ?_⟩
    · apply add_le_add
      · exact replicate_le_of_le hrem_le
      · exact Multiset.map_le_map hR0_le
    · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
        multiset_sum_map_mul, hR0_sum]
      have hdm : r / d * d + r % d = r := by rw [mul_comm]; exact Nat.div_add_mod r d
      omega
    · intro Q ⟨hQ_le, hQ_sum⟩
      have hQ_count : Q.count 1 ≤ d - 1 := by
        calc Q.count 1 ≤ P'.count 1 := Multiset.count_le_of_le 1 hQ_le
          _ = d - 1 := hcount1
      have hQ_filt : Q.filter (· ≠ 1) ≤ P.map (· * d) := by
        rw [← hfilt]
        exact Multiset.filter_le_filter _ hQ_le
      have hQ_div : ∀ x ∈ Q.filter (· ≠ 1), d ∣ x := by
        intro x hx
        have hx' : x ∈ P.map (· * d) := Multiset.mem_of_le hQ_filt hx
        rw [Multiset.mem_map] at hx'
        rcases hx' with ⟨y, _, rfl⟩
        exact dvd_mul_left d y
      set R : Multiset ℕ := (Q.filter (· ≠ 1)).map (· / d)
      have hR_le : R ≤ P := by
        have h1 : R ≤ (P.map (· * d)).map (· / d) := Multiset.map_le_map hQ_filt
        rwa [multiset_map_mul_map_div P (by omega)] at h1
      have hQ_split : Q = Multiset.replicate (Q.count 1) 1 + R.map (· * d) := by
        conv_lhs => rw [multiset_eq_ones_add_filter Q]
        rw [multiset_map_div_map_mul hQ_div]
      have hsum_eq : Q.count 1 + R.sum * d = r := by
        have := congrArg Multiset.sum hQ_split
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
          multiset_sum_map_mul, hQ_sum] at this
        omega
      have hc_eq : Q.count 1 = r % d := by
        have h1 : (Q.count 1 + R.sum * d) % d = Q.count 1 := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [← hsum_eq]
        exact h1.symm
      have hR_sum : R.sum = r / d := by
        have hdm : r / d * d + r % d = r := by rw [mul_comm]; exact Nat.div_add_mod r d
        have hmul : R.sum * d = r / d * d := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
      have hR_eq : R = R0 := hR0_uniq R ⟨hR_le, hR_sum⟩
      rw [hQ_split, hc_eq, hR_eq]

private lemma ofFactorization_mem {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) :
    IsPerfectPartition (l.prod - 1) (ofFactorization l) := by
  induction l with
  | nil =>
    refine ⟨by simp [ofFactorization], by simp [ofFactorization], ?_⟩
    intro r hr
    simp only [List.prod_nil] at hr
    have hr0 : r = 0 := by omega
    subst hr0
    refine ⟨0, ⟨le_refl 0, rfl⟩, fun Q ⟨hQ, _⟩ => Multiset.le_zero.mp hQ⟩
  | cons d ds ih =>
    have hd : 2 ≤ d := hl d (by simp)
    have hds : ∀ x ∈ ds, 2 ≤ x := fun x hx => hl x (by simp [hx])
    have hds_pos : 1 ≤ ds.prod := prod_pos_of_ge_two hds
    have hstep := isPerfect_step hd (ih hds)
    rw [show ds.prod - 1 + 1 = ds.prod by omega] at hstep
    simpa [ofFactorization, List.prod_cons] using hstep

private lemma ofFactorization_count_one {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) :
    match l with
    | [] => (ofFactorization l).count 1 = 0
    | d :: _ => (ofFactorization l).count 1 = d - 1 := by
  cases l with
  | nil => simp [ofFactorization]
  | cons d ds =>
    have hd : 2 ≤ d := hl d (by simp)
    have hds : ∀ x ∈ ds, 2 ≤ x := fun x hx => hl x (by simp [hx])
    have hpos := (ofFactorization_mem hds).1
    have h0 : ((ofFactorization ds).map (· * d)).count 1 = 0 := by
      rw [Multiset.count_eq_zero, Multiset.mem_map]
      rintro ⟨y, hy, heq⟩
      have := hpos y hy
      nlinarith
    simp [ofFactorization, h0]

private lemma ofFactorization_inj {l1 l2 : List ℕ}
    (h1 : ∀ x ∈ l1, 2 ≤ x) (h2 : ∀ x ∈ l2, 2 ≤ x)
    (heq : ofFactorization l1 = ofFactorization l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons d ds =>
      have hd : 2 ≤ d := h2 d (by simp)
      have hc1 := ofFactorization_count_one h1
      have hc2 := ofFactorization_count_one h2
      rw [heq] at hc1
      omega
  | cons d1 ds1 ih =>
    cases l2 with
    | nil =>
      have hd : 2 ≤ d1 := h1 d1 (by simp)
      have hc1 := ofFactorization_count_one h1
      have hc2 := ofFactorization_count_one h2
      rw [heq] at hc1
      omega
    | cons d2 ds2 =>
      have hd1 : 2 ≤ d1 := h1 d1 (by simp)
      have hd2 : 2 ≤ d2 := h2 d2 (by simp)
      have hc1 := ofFactorization_count_one h1
      have hc2 := ofFactorization_count_one h2
      have hdeq : d1 = d2 := by
        rw [heq] at hc1
        omega
      subst hdeq
      have hds1 : ∀ x ∈ ds1, 2 ≤ x := fun x hx => h1 x (by simp [hx])
      have hds2 : ∀ x ∈ ds2, 2 ≤ x := fun x hx => h2 x (by simp [hx])
      have hmap : (ofFactorization ds1).map (· * d1) = (ofFactorization ds2).map (· * d1) := by
        have h := heq
        simp only [ofFactorization] at h
        exact add_left_cancel h
      have hrec : ofFactorization ds1 = ofFactorization ds2 := by
        have h := congrArg (Multiset.map (· / d1)) hmap
        rwa [multiset_map_mul_map_div _ (by omega), multiset_map_mul_map_div _ (by omega)] at h
      rw [ih hds1 hds2 hrec]

private lemma perfect_div_all_nonone {k : ℕ} {P : Multiset ℕ}
    (hP : IsPerfectPartition k P) :
    ∀ Q' : Multiset ℕ, Q' ≤ P.filter (· ≠ 1) → (P.count 1 + 1) ∣ Q'.sum := by
  rcases hP with ⟨hpos, hsum, huniq⟩
  set c := P.count 1
  set d := c + 1
  by_contra hbad
  push Not at hbad
  have hex : ∃ s : ℕ, ∃ Q' : Multiset ℕ, Q' ≤ P.filter (· ≠ 1) ∧ Q'.sum = s ∧ ¬ d ∣ s := by
    rcases hbad with ⟨Q', hle, hndvd⟩
    exact ⟨Q'.sum, Q', hle, rfl, hndvd⟩
  classical
  let s := Nat.find hex
  obtain ⟨Q', hQ'_le, hQ'_sum, hndvd⟩ := Nat.find_spec hex
  have hmin : ∀ Q₁' : Multiset ℕ, Q₁' ≤ P.filter (· ≠ 1) → Q₁'.sum < s → d ∣ Q₁'.sum := by
    intro Q₁' hle hlt
    by_contra hnd
    exact Nat.find_min hex hlt ⟨Q₁', hle, rfl, hnd⟩
  have hs_le_k : s ≤ k := by
    change Nat.find hex ≤ k
    rw [← hQ'_sum, ← hsum]
    obtain ⟨T, hT⟩ := Multiset.le_iff_exists_add.mp (hQ'_le.trans (Multiset.filter_le _ _))
    rw [hT, Multiset.sum_add]
    exact Nat.le_add_right _ _
  set q := s / d
  set rem := s % d
  have hrem_pos : 1 ≤ rem := by
    have : rem ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    omega
  have hrem_le_c : rem ≤ c := by
    have := Nat.mod_lt s (by omega : 0 < d)
    omega
  have hdm : q * d + rem = s := by
    change s / d * d + s % d = s
    rw [mul_comm]
    exact Nat.div_add_mod s d
  have hqd_lt_s : q * d < s := by omega
  have hqd_le_k : q * d ≤ k := by omega
  obtain ⟨Q₁, ⟨hQ₁_le, hQ₁_sum⟩, _⟩ := huniq (q * d) hqd_le_k
  set Q₁' := Q₁.filter (· ≠ 1)
  have hQ₁'_le : Q₁' ≤ P.filter (· ≠ 1) := Multiset.filter_le_filter _ hQ₁_le
  have hQ₁_split := multiset_eq_ones_add_filter Q₁
  have hQ₁_sum_split : Q₁.count 1 + Q₁'.sum = q * d := by
    have := congrArg Multiset.sum hQ₁_split
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, hQ₁_sum] at this
    change q * d = Q₁.count 1 + Q₁'.sum at this
    exact this.symm
  have hQ₁'_lt : Q₁'.sum < s := by omega
  have hQ₁'_dvd : d ∣ Q₁'.sum := hmin Q₁' hQ₁'_le hQ₁'_lt
  have hQ₁_c_le : Q₁.count 1 ≤ c := Multiset.count_le_of_le 1 hQ₁_le
  have hQ₁_c_zero : Q₁.count 1 = 0 := by
    rcases hQ₁'_dvd with ⟨t, ht⟩
    have hmod : (Q₁.count 1 + d * t) % d = (q * d) % d := by
      rw [← ht, hQ₁_sum_split]
    rw [Nat.add_mul_mod_self_left, Nat.mul_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
    exact hmod
  have hQ₁'_sum_eq : Q₁'.sum = q * d := by omega
  set Q₂ : Multiset ℕ := Multiset.replicate rem 1 + Q₁'
  have hQ₂_le : Q₂ ≤ P := by
    rw [multiset_eq_ones_add_filter P]
    exact add_le_add (replicate_le_of_le hrem_le_c) hQ₁'_le
  have hQ₂_sum : Q₂.sum = s := by
    simp only [Q₂, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, hQ₁'_sum_eq]
    omega
  have hQ'_le_P : Q' ≤ P := hQ'_le.trans (Multiset.filter_le _ _)
  have heq : Q₂ = Q' := by
    obtain ⟨U, _, hU⟩ := huniq s hs_le_k
    exact (hU Q₂ ⟨hQ₂_le, hQ₂_sum⟩).trans (hU Q' ⟨hQ'_le_P, hQ'_sum⟩).symm
  have hcQ₂ : 1 ≤ Q₂.count 1 := by
    simp only [Q₂, Multiset.count_add, Multiset.count_replicate_self]
    omega
  have hcQ' : Q'.count 1 = 0 := by
    have h1 : Q'.count 1 ≤ (P.filter (· ≠ 1)).count 1 := Multiset.count_le_of_le 1 hQ'_le
    have h2 : (P.filter (· ≠ 1)).count 1 = 0 := by simp
    omega
  rw [heq] at hcQ₂
  omega

private lemma ofFactorization_surj : ∀ k : ℕ, ∀ P : Multiset ℕ,
    IsPerfectPartition k P →
      ∃ l : List ℕ, (∀ x ∈ l, 2 ≤ x) ∧ l.prod = k + 1 ∧ ofFactorization l = P := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro P hP
    by_cases hk : k = 0
    · subst hk
      refine ⟨[], by simp, rfl, ?_⟩
      rcases hP with ⟨hpos, hsum, _⟩
      by_contra hne
      obtain ⟨x, hx_mem⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm hne)
      have hx : 0 < x := hpos x hx_mem
      rw [← Multiset.cons_erase hx_mem, Multiset.sum_cons] at hsum
      omega
    · rcases hP with ⟨hpos, hsum, huniq⟩
      have hP_full : IsPerfectPartition k P := ⟨hpos, hsum, huniq⟩
      obtain ⟨Q1, ⟨hQ1_le, hQ1_sum⟩, _⟩ := huniq 1 (by omega)
      have h1_mem : 1 ∈ P := by
        have hQ1_ne : Q1 ≠ 0 := by
          intro hz; rw [hz] at hQ1_sum; simp at hQ1_sum
        obtain ⟨x, hx_mem⟩ := Multiset.exists_mem_of_ne_zero hQ1_ne
        have hxpos : 0 < x := hpos x (Multiset.mem_of_le hQ1_le hx_mem)
        have hsum_eq : x + (Q1.erase x).sum = 1 := by
          rw [← Multiset.cons_erase hx_mem, Multiset.sum_cons] at hQ1_sum
          exact hQ1_sum
        have hx1 : x = 1 := by omega
        subst hx1
        exact Multiset.mem_of_le hQ1_le hx_mem
      set c := P.count 1
      have hc_pos : 1 ≤ c := Multiset.count_pos.mpr h1_mem
      set d := c + 1
      have hd : 2 ≤ d := by omega
      set P' := P.filter (· ≠ 1)
      have hdiv_all : ∀ Q' : Multiset ℕ, Q' ≤ P' → d ∣ Q'.sum :=
        perfect_div_all_nonone hP_full
      have hdiv_mem : ∀ x ∈ P', d ∣ x := by
        intro x hx
        have hle : ({x} : Multiset ℕ) ≤ P' := Multiset.singleton_le.mpr hx
        simpa using hdiv_all {x} hle
      have hP_split := multiset_eq_ones_add_filter P
      have hsum_split : c + P'.sum = k := by
        have := congrArg Multiset.sum hP_split
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, hsum] at this
        change k = c + P'.sum at this
        exact this.symm
      set P_red : Multiset ℕ := P'.map (· / d)
      set m := P_red.sum
      have hmd : m * d = P'.sum := multiset_sum_map_div hdiv_mem
      have hcd : d = c + 1 := rfl
      have hk1 : d * (m + 1) = k + 1 := by nlinarith
      have hm_lt : m < k := by nlinarith
      have hPred_perf : IsPerfectPartition m P_red := by
        refine ⟨?_, rfl, ?_⟩
        · intro y hy
          rw [Multiset.mem_map] at hy
          rcases hy with ⟨x, hx, rfl⟩
          have hx_pos : 0 < x := hpos x (Multiset.mem_of_le (Multiset.filter_le _ _) hx)
          rcases hdiv_mem x hx with ⟨t, ht⟩
          have ht_pos : 0 < t := by nlinarith
          rw [ht, Nat.mul_div_cancel_left t (by omega)]
          exact ht_pos
        · intro r hr
          have hrd_le : r * d ≤ k := by nlinarith
          obtain ⟨Q0, ⟨hQ0_le, hQ0_sum⟩, hQ0_uniq⟩ := huniq (r * d) hrd_le
          set Q0' := Q0.filter (· ≠ 1)
          have hQ0'_le : Q0' ≤ P' := Multiset.filter_le_filter _ hQ0_le
          have hQ0_split := multiset_eq_ones_add_filter Q0
          have hQ0_sum_split : Q0.count 1 + Q0'.sum = r * d := by
            have := congrArg Multiset.sum hQ0_split
            simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
              hQ0_sum] at this
            change r * d = Q0.count 1 + Q0'.sum at this
            exact this.symm
          have hQ0_c_zero : Q0.count 1 = 0 := by
            rcases hdiv_all Q0' hQ0'_le with ⟨t, ht⟩
            have hc_le : Q0.count 1 ≤ c := Multiset.count_le_of_le 1 hQ0_le
            have hmod : (Q0.count 1 + d * t) % d = (r * d) % d := by
              rw [← ht, hQ0_sum_split]
            rw [Nat.add_mul_mod_self_left, Nat.mul_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
            exact hmod
          have hQ0_eq : Q0 = Q0' := by
            rw [hQ0_split, hQ0_c_zero]
            simp only [Multiset.replicate_zero, zero_add]
            rfl
          have hQ0'_div : ∀ x ∈ Q0', d ∣ x := fun x hx => hdiv_mem x (Multiset.mem_of_le hQ0'_le hx)
          refine ⟨Q0'.map (· / d), ⟨Multiset.map_le_map hQ0'_le, ?_⟩, ?_⟩
          · have hmul : (Q0'.map (· / d)).sum * d = r * d := by
              rw [multiset_sum_map_div hQ0'_div]
              omega
            exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
          · intro R ⟨hR_le, hR_sum⟩
            have hRm_le : R.map (· * d) ≤ P := by
              calc R.map (· * d) ≤ P_red.map (· * d) := Multiset.map_le_map hR_le
                _ = P' := multiset_map_div_map_mul hdiv_mem
                _ ≤ P := Multiset.filter_le _ _
            have hRm_sum : (R.map (· * d)).sum = r * d := by
              rw [multiset_sum_map_mul, hR_sum]
            have hRm_eq : R.map (· * d) = Q0' := by
              rw [← hQ0_eq]
              exact hQ0_uniq (R.map (· * d)) ⟨hRm_le, hRm_sum⟩
            have h := congrArg (Multiset.map (· / d)) hRm_eq
            rwa [multiset_map_mul_map_div R (by omega)] at h
      obtain ⟨ds, hds_ge, hds_prod, hds_eq⟩ := ih m hm_lt P_red hPred_perf
      refine ⟨d :: ds, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hd
        · exact hds_ge x hx'
      · rw [List.prod_cons, hds_prod, hk1]
      · simp only [ofFactorization, hds_eq, show d - 1 = c by omega]
        dsimp only [P_red]
        rw [multiset_map_div_map_mul hdiv_mem]
        exact hP_split.symm

private lemma perfectPartitions_eq_A002033 (k : ℕ) : perfectPartitions k = A002033 k := by
  unfold perfectPartitions A002033
  symm
  exact Set.ncard_congr (fun l _ => ofFactorization l)
    (fun l ⟨hl, hprod⟩ => by
      have h := ofFactorization_mem hl
      rwa [hprod, Nat.add_sub_cancel] at h)
    (fun l1 l2 ⟨h1, _⟩ ⟨h2, _⟩ heq => ofFactorization_inj h1 h2 heq)
    (fun P hP => by
      obtain ⟨l, hl, hprod, heq⟩ := ofFactorization_surj k P hP
      exact ⟨l, ⟨hl, hprod⟩, heq⟩)

private lemma row_sum_genuine (n : ℕ) (hn : 1 < n) :
    ∑ m ∈ Finset.range (n.primeFactorsList.length + 1), TBox n m = perfectPartitions (n - 1) := by
  have hsum : ∑ m ∈ Finset.range (n.primeFactorsList.length + 1), TBox n m =
      ∑ m ∈ Finset.range (n.primeFactorsList.length + 1), T n m := by
    apply Finset.sum_congr rfl
    intro m _
    exact TBox_eq_T n hn m
  rw [hsum, perfectPartitions_eq_A002033, parent_main n hn]

end A334996C2

theorem OMA.solution : type_of% @OMA.S_oeis_a334996_c2.main :=
  ⟨A334996C2.parent_main, A334996C2.TBox_eq_T,
   A334996C2.perfectPartitions_eq_A002033, A334996C2.row_sum_genuine⟩
